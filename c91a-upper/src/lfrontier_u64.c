/* 256-shard lock-free parallel on-the-fly Floating L-Frontier Bellman MDP solver (uint64_t trit-diff keys). */
#include <assert.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>
#ifdef __APPLE__
#include <mach/mach.h>
#endif

#define MAX_W 10
#define INF_VAL 99
#define N_SHARDS 256
#define CERT_U64_MAGIC 0x4339315536343031ULL /* "C91U6401" */

enum {
    MODE_FULL = 0,
    MODE_LEX1 = 1,
    MODE_LEX2 = 2,
    MODE_STRICT_LEX = 3
};

typedef struct {
    uint64_t magic;
    int32_t w;
    int32_t mode;
    uint64_t N_closed;
    int64_t S;
    int64_t gap;
    uint64_t flags; /* bit 0 = has_pi */
} U64Header;

typedef struct {
    int w;
    int mode;
    uint32_t mask_bits;
    int shift_side; /* 3 * w */
} Cfg;

typedef struct {
    uint64_t *keys;
    uint32_t *ht;
    uint32_t *bucket_off;
    uint32_t count;
    uint32_t cap;
    uint32_t ht_cap;
    uint32_t head;
    uint32_t bucket_mask;
    int bucket_shift;
} Shard;

typedef struct {
    uint64_t *arr;
    uint32_t count;
    uint32_t cap;
} PushBuf;

static Shard shards[N_SHARDS];
static uint64_t shard_offset[N_SHARDS + 1];
static PushBuf *tbufs = NULL; /* [T][N_SHARDS] */
static int g_threads = 28;
static Cfg g_cfg;
static uint64_t g_max_states = 3000000000ULL;

static void die(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(1);
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static double peak_rss_mb(void) {
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
#ifdef __APPLE__
    return (double)ru.ru_maxrss / (1024.0 * 1024.0);
#else
    return (double)ru.ru_maxrss / 1024.0;
#endif
}

static double curr_rss_mb(void) {
#ifdef __APPLE__
    struct mach_task_basic_info info;
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO,
                  (task_info_t)&info, &count) == KERN_SUCCESS) {
        return (double)info.resident_size / (1024.0 * 1024.0);
    }
#endif
    return peak_rss_mb();
}

static inline uint64_t hash_u64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint32_t pack_side(const int *arr, uint32_t bits, int w) {
    uint32_t r = 0;
    int seen_inf = 0;
    for (int k = 1; k <= w; k++) {
        uint32_t enc;
        if (arr[k] == INF_VAL) {
            enc = 3U;
            seen_inf = 1;
        } else {
            assert(!seen_inf);
            int d = arr[k] - arr[k - 1];
            assert(d >= -1 && d <= 1);
            enc = (uint32_t)(d + 1);
        }
        r = (r << 2) | enc;
    }
    return (r << w) | (bits & ((1U << w) - 1U));
}

static inline void unpack_side(uint32_t side, int w, uint32_t mask, int *arr, uint32_t *bits_out) {
    *bits_out = side & mask;
    uint32_t t = side >> w;
    int encs[MAX_W + 1];
    for (int k = w; k >= 1; k--) {
        encs[k] = (int)(t & 3U);
        t >>= 2;
    }
    arr[0] = 0;
    int seen_inf = 0;
    for (int k = 1; k <= w; k++) {
        if (encs[k] == 3) {
            seen_inf = 1;
            arr[k] = INF_VAL;
        } else {
            assert(!seen_inf);
            arr[k] = arr[k - 1] + (encs[k] - 1);
        }
    }
}

static inline void unpack_key(uint64_t key, const Cfg *cfg, int *R, int *C, uint32_t *xb, uint32_t *yb) {
    uint32_t side_mask = (1U << cfg->shift_side) - 1U;
    uint32_t r = (uint32_t)(key >> cfg->shift_side);
    uint32_t c = (uint32_t)(key & side_mask);
    unpack_side(r, cfg->w, cfg->mask_bits, R, xb);
    unpack_side(c, cfg->w, cfg->mask_bits, C, yb);
}

static inline uint64_t canonicalize(const int *R, const int *C, uint32_t xb, uint32_t yb, const Cfg *cfg) {
    uint32_t r0 = pack_side(R, xb, cfg->w);
    uint32_t c0 = pack_side(C, yb, cfg->w);
    uint32_t r1 = r0 ^ cfg->mask_bits;
    uint32_t c1 = c0 ^ cfg->mask_bits;
    int sh = cfg->shift_side;

    uint64_t k0 = ((uint64_t)r0 << sh) | (uint64_t)c0;
    uint64_t k1 = ((uint64_t)r1 << sh) | (uint64_t)c1;
    uint64_t k2 = ((uint64_t)c0 << sh) | (uint64_t)r0;
    uint64_t k3 = ((uint64_t)c1 << sh) | (uint64_t)r1;

    uint64_t best = k0;
    if (k1 < best) best = k1;
    if (k2 < best) best = k2;
    if (k3 < best) best = k3;
    return best;
}

static inline uint64_t step_dir(const int *R_in, const int *C_in, uint32_t xb_in, uint32_t yb_in,
                                int dir, uint32_t new_bit, const Cfg *cfg, int *cost_out) {
    const int w = cfg->w;
    const int *R = (dir == 0) ? R_in : C_in;
    const int *C = (dir == 0) ? C_in : R_in;
    uint32_t xb = (dir == 0) ? xb_in : yb_in;
    uint32_t yb = (dir == 0) ? yb_in : xb_in;

    int nR[MAX_W + 1];
    nR[w] = (R[w] == INF_VAL) ? INF_VAL : (R[w] + 1);
    for (int k = w - 1; k >= 0; k--) {
        uint32_t yk = (yb >> k) & 1U;
        int sub = (new_bit == yk) ? 0 : 1;
        int v = (R[k] == INF_VAL) ? INF_VAL : (R[k] + 1);
        if (nR[k + 1] != INF_VAL && nR[k + 1] + 1 < v) v = nR[k + 1] + 1;
        if (R[k + 1] != INF_VAL && R[k + 1] + sub < v) v = R[k + 1] + sub;
        nR[k] = v;
    }
    int d0 = nR[0];
    assert(d0 >= -1 && d0 <= 1);
    *cost_out = d0;

    int R_new[MAX_W + 1], C_new[MAX_W + 1];
    R_new[0] = 0;
    C_new[0] = 0;
    for (int k = 1; k <= w; k++) {
        R_new[k] = (nR[k] == INF_VAL) ? INF_VAL : (nR[k] - d0);
    }
    C_new[1] = -d0;
    for (int k = 2; k <= w; k++) {
        C_new[k] = (C[k - 1] == INF_VAL) ? INF_VAL : (C[k - 1] - d0);
    }
    uint32_t nxb = ((xb << 1) | new_bit) & cfg->mask_bits;
    if (dir == 0) return canonicalize(R_new, C_new, nxb, yb, cfg);
    else return canonicalize(C_new, R_new, yb, nxb, cfg);
}

static inline void allowed_actions(const int *R, const int *C, const Cfg *cfg, int *ax, int *ay) {
    const int w = cfg->w;
    switch (cfg->mode) {
    case MODE_FULL:
        *ax = 1; *ay = 1;
        return;
    case MODE_LEX1:
        if (R[w] < C[w]) { *ax = 1; *ay = 0; }
        else if (C[w] < R[w]) { *ax = 0; *ay = 1; }
        else { *ax = 1; *ay = 1; }
        return;
    case MODE_LEX2:
        if (R[w] != C[w]) {
            if (R[w] < C[w]) { *ax = 1; *ay = 0; }
            else { *ax = 0; *ay = 1; }
        } else if (R[w - 1] != C[w - 1]) {
            if (R[w - 1] < C[w - 1]) { *ax = 1; *ay = 0; }
            else { *ax = 0; *ay = 1; }
        } else {
            *ax = 1; *ay = 1;
        }
        return;
    case MODE_STRICT_LEX:
        for (int k = w; k >= 1; k--) {
            if (R[k] < C[k]) { *ax = 1; *ay = 0; return; }
            if (C[k] < R[k]) { *ax = 0; *ay = 1; return; }
        }
        *ax = 1; *ay = 0; /* canonical X on tie */
        return;
    default:
        die("Unknown mode");
    }
}

static inline uint32_t shard_lookup(const Shard *s, uint64_t key, uint64_t h) {
    if (s->bucket_off) {
        uint32_t bk = (uint32_t)((h >> s->bucket_shift) & s->bucket_mask);
        uint32_t beg = s->bucket_off[bk];
        uint32_t end = s->bucket_off[bk + 1U];
        const uint64_t *keys = s->keys;
        for (uint32_t i = beg; i < end; i++) {
            if (keys[i] == key) return i;
        }
        return UINT32_MAX;
    }
    uint64_t mask = (uint64_t)s->ht_cap - 1ULL;
    uint64_t slot = h & mask;
    while (s->ht[slot] != UINT32_MAX) {
        uint32_t id = s->ht[slot];
        if (s->keys[id] == key) return id;
        slot = (slot + 1ULL) & mask;
    }
    return UINT32_MAX;
}

static inline uint64_t global_lookup(uint64_t key) {
    uint64_t h = hash_u64(key);
    uint32_t sh = (uint32_t)(h >> 56);
    uint32_t lid = shard_lookup(&shards[sh], key, h);
    assert(lid != UINT32_MAX);
    return shard_offset[sh] + (uint64_t)lid;
}

static void shard_rehash(Shard *s, uint32_t new_ht_cap) {
    uint32_t *nht = (uint32_t *)malloc((size_t)new_ht_cap * sizeof(uint32_t));
    if (!nht) die("OOM shard_rehash");
    memset(nht, 0xFF, (size_t)new_ht_cap * sizeof(uint32_t));
    uint64_t mask = (uint64_t)new_ht_cap - 1ULL;
    for (uint32_t i = 0; i < s->count; i++) {
        uint64_t slot = hash_u64(s->keys[i]) & mask;
        while (nht[slot] != UINT32_MAX) slot = (slot + 1ULL) & mask;
        nht[slot] = i;
    }
    free(s->ht);
    s->ht = nht;
    s->ht_cap = new_ht_cap;
}

static void shard_insert(Shard *s, uint64_t key) {
    if ((uint64_t)s->count * 100ULL >= (uint64_t)s->ht_cap * 65ULL) {
        shard_rehash(s, s->ht_cap * 2U);
    }
    uint64_t mask = (uint64_t)s->ht_cap - 1ULL;
    uint64_t slot = hash_u64(key) & mask;
    while (s->ht[slot] != UINT32_MAX) {
        if (s->keys[s->ht[slot]] == key) return;
        slot = (slot + 1ULL) & mask;
    }
    if (s->count >= s->cap) {
        uint32_t ncap = s->cap + s->cap / 2U;
        if (ncap <= s->cap) ncap = s->cap + 1024U;
        uint64_t *nk = (uint64_t *)realloc(s->keys, (size_t)ncap * sizeof(uint64_t));
        if (!nk) die("OOM growing shard keys");
        s->keys = nk;
        s->cap = ncap;
    }
    uint32_t id = s->count++;
    s->keys[id] = key;
    s->ht[slot] = id;
}

static inline void push_buf(PushBuf *pb, uint64_t key) {
    if (pb->count >= pb->cap) {
        uint32_t ncap = pb->cap ? (pb->cap * 2U) : 256U;
        uint64_t *na = (uint64_t *)realloc(pb->arr, (size_t)ncap * sizeof(uint64_t));
        if (!na) die("OOM push_buf");
        pb->arr = na;
        pb->cap = ncap;
    }
    pb->arr[pb->count++] = key;
}

/* Sharded BFS threads */
static atomic_uint g_work_sh;

typedef struct {
    int tid;
} BFSWorkerArg;

static void *bfs_phase1_worker(void *arg) {
    int tid = ((BFSWorkerArg *)arg)->tid;
    PushBuf *my_bufs = &tbufs[tid * N_SHARDS];
    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        const Shard *s = &shards[sh];
        for (uint32_t i = s->head; i < s->count; i++) {
            int R[MAX_W + 1], C[MAX_W + 1];
            uint32_t xb, yb;
            unpack_key(s->keys[i], &g_cfg, R, C, &xb, &yb);
            int ax = 0, ay = 0;
            allowed_actions(R, C, &g_cfg, &ax, &ay);
            if (ax) {
                for (uint32_t b = 0; b < 2U; b++) {
                    int dummy = 0;
                    uint64_t nk = step_dir(R, C, xb, yb, 0, b, &g_cfg, &dummy);
                    uint64_t h = hash_u64(nk);
                    uint32_t dst = (uint32_t)(h >> 56);
                    if (shard_lookup(&shards[dst], nk, h) == UINT32_MAX) {
                        push_buf(&my_bufs[dst], nk);
                    }
                }
            }
            if (ay) {
                for (uint32_t b = 0; b < 2U; b++) {
                    int dummy = 0;
                    uint64_t nk = step_dir(R, C, xb, yb, 1, b, &g_cfg, &dummy);
                    uint64_t h = hash_u64(nk);
                    uint32_t dst = (uint32_t)(h >> 56);
                    if (shard_lookup(&shards[dst], nk, h) == UINT32_MAX) {
                        push_buf(&my_bufs[dst], nk);
                    }
                }
            }
        }
    }
    return NULL;
}

static void *bfs_phase2_worker(void *arg) {
    (void)arg;
    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        Shard *s = &shards[sh];
        for (int t = 0; t < g_threads; t++) {
            PushBuf *pb = &tbufs[t * N_SHARDS + (int)sh];
            for (uint32_t k = 0; k < pb->count; k++) {
                shard_insert(s, pb->arr[k]);
            }
            pb->count = 0;
            if (pb->cap > 65536U) {
                pb->arr = (uint64_t *)realloc(pb->arr, 4096U * sizeof(uint64_t));
                pb->cap = 4096U;
            }
        }
    }
    return NULL;
}

static uint64_t run_sharded_bfs(uint64_t est_total, int verbose) {
    double t0 = now_sec();
    uint64_t est_sh = (est_total / N_SHARDS);
    est_sh = est_sh + est_sh / 8ULL + 64ULL;
    uint32_t init_cap = (est_sh > 40000000ULL) ? 40000000U : (uint32_t)est_sh;
    if (init_cap < 256U) init_cap = 256U;
    uint32_t init_ht = 512U;
    while ((uint64_t)init_ht * 65ULL < (uint64_t)init_cap * 100ULL) init_ht <<= 1;

    for (int sh = 0; sh < N_SHARDS; sh++) {
        shards[sh].keys = (uint64_t *)malloc((size_t)init_cap * sizeof(uint64_t));
        shards[sh].ht = (uint32_t *)malloc((size_t)init_ht * sizeof(uint32_t));
        if (!shards[sh].keys || !shards[sh].ht) die("OOM shard init");
        memset(shards[sh].ht, 0xFF, (size_t)init_ht * sizeof(uint32_t));
        shards[sh].count = 0;
        shards[sh].cap = init_cap;
        shards[sh].ht_cap = init_ht;
        shards[sh].head = 0;
    }

    tbufs = (PushBuf *)calloc((size_t)g_threads * N_SHARDS, sizeof(PushBuf));
    if (!tbufs) die("OOM tbufs");

    int R0[MAX_W + 1], C0[MAX_W + 1];
    R0[0] = 0; C0[0] = 0;
    for (int k = 1; k <= g_cfg.w; k++) { R0[k] = INF_VAL; C0[k] = INF_VAL; }
    uint64_t s_empty_key = canonicalize(R0, C0, 0, 0, &g_cfg);
    uint32_t empty_sh = (uint32_t)(hash_u64(s_empty_key) >> 56);
    shard_insert(&shards[empty_sh], s_empty_key);

    pthread_t *tids = (pthread_t *)calloc((size_t)g_threads, sizeof(pthread_t));
    BFSWorkerArg *wargs = (BFSWorkerArg *)calloc((size_t)g_threads, sizeof(BFSWorkerArg));
    for (int t = 0; t < g_threads; t++) wargs[t].tid = t;

    uint64_t total = 1;
    int depth = 0;
    for (;;) {
        uint64_t frontier = 0;
        for (int sh = 0; sh < N_SHARDS; sh++) frontier += (uint64_t)(shards[sh].count - shards[sh].head);
        if (frontier == 0) break;

        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < g_threads; t++) pthread_create(&tids[t], NULL, bfs_phase1_worker, &wargs[t]);
        for (int t = 0; t < g_threads; t++) pthread_join(tids[t], NULL);

        for (int sh = 0; sh < N_SHARDS; sh++) shards[sh].head = shards[sh].count;

        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < g_threads; t++) pthread_create(&tids[t], NULL, bfs_phase2_worker, &wargs[t]);
        for (int t = 0; t < g_threads; t++) pthread_join(tids[t], NULL);

        total = 0;
        for (int sh = 0; sh < N_SHARDS; sh++) total += (uint64_t)shards[sh].count;
        depth++;
        if (verbose && (depth <= 12 || depth % 5 == 0)) {
            fprintf(stderr, "  BFS depth=%2d frontier=%llu total=%llu (%.1fs, RSS=%.1f MB)\n",
                    depth, (unsigned long long)frontier, (unsigned long long)total,
                    now_sec() - t0, peak_rss_mb());
        }
        if (total > g_max_states) {
            fprintf(stderr, "Exceeded max_states_limit (%llu > %llu)\n",
                    (unsigned long long)total, (unsigned long long)g_max_states);
            exit(2);
        }
    }

    for (size_t i = 0; i < (size_t)g_threads * N_SHARDS; i++) free(tbufs[i].arr);
    free(tbufs); tbufs = NULL;
    free(tids); free(wargs);

    shard_offset[0] = 0;
    for (int sh = 0; sh < N_SHARDS; sh++) shard_offset[sh + 1] = shard_offset[sh] + (uint64_t)shards[sh].count;
    return shard_offset[N_SHARDS];
}

/* Parallel on-the-fly VI (supports double or float) */
typedef struct {
    int tid;
    int use_f32;
    const void *v_in;
    void *v_out;
    double lo_diff;
    double hi_diff;
} VIArg;

static inline double load_v(const void *vp, uint64_t gid, int use_f32) {
    return use_f32 ? (double)((const float *)vp)[gid] : ((const double *)vp)[gid];
}
static inline void store_v(void *vp, uint64_t gid, double val, int use_f32) {
    if (use_f32) ((float *)vp)[gid] = (float)val;
    else ((double *)vp)[gid] = val;
}

static void *vi_otf_worker(void *arg) {
    VIArg *wa = (VIArg *)arg;
    double mn = 1e100, mx = -1e100;
    const void *vin = wa->v_in;
    void *vout = wa->v_out;
    int f32 = wa->use_f32;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        const Shard *s = &shards[sh];
        uint64_t off = shard_offset[sh];
        for (uint32_t i = 0; i < s->count; i++) {
            uint64_t u = off + (uint64_t)i;
            int R[MAX_W + 1], C[MAX_W + 1];
            uint32_t xb, yb;
            unpack_key(s->keys[i], &g_cfg, R, C, &xb, &yb);
            int ax = 0, ay = 0;
            allowed_actions(R, C, &g_cfg, &ax, &ay);
            double best = 1e100;
            if (ax) {
                int c0 = 0, c1 = 0;
                uint64_t k0 = step_dir(R, C, xb, yb, 0, 0U, &g_cfg, &c0);
                uint64_t k1 = step_dir(R, C, xb, yb, 0, 1U, &g_cfg, &c1);
                uint64_t n0 = global_lookup(k0);
                uint64_t n1 = global_lookup(k1);
                best = 0.5 * ((double)c0 + load_v(vin, n0, f32) + (double)c1 + load_v(vin, n1, f32));
            }
            if (ay) {
                int c0 = 0, c1 = 0;
                uint64_t k0 = step_dir(R, C, xb, yb, 1, 0U, &g_cfg, &c0);
                uint64_t k1 = step_dir(R, C, xb, yb, 1, 1U, &g_cfg, &c1);
                uint64_t n0 = global_lookup(k0);
                uint64_t n1 = global_lookup(k1);
                double vy = 0.5 * ((double)c0 + load_v(vin, n0, f32) + (double)c1 + load_v(vin, n1, f32));
                if (vy < best) best = vy;
            }
            store_v(vout, u, best, f32);
            double d = best - load_v(vin, u, f32);
            if (d < mn) mn = d;
            if (d > mx) mx = d;
        }
    }
    wa->lo_diff = mn;
    wa->hi_diff = mx;
    return NULL;
}

/* Fixed-policy parallel evaluation (when pi != NULL, uses pi[u]; when pi == NULL, uses strict_lex) */
typedef struct {
    int use_f32;
    const uint8_t *pi;
    const void *v_in;
    void *v_out;
    double lo_diff;
    double hi_diff;
} PEArg;

static void *pe_otf_worker(void *arg) {
    PEArg *pa = (PEArg *)arg;
    double mn = 1e100, mx = -1e100;
    const void *vin = pa->v_in;
    void *vout = pa->v_out;
    int f32 = pa->use_f32;
    const uint8_t *pi = pa->pi;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        const Shard *s = &shards[sh];
        uint64_t off = shard_offset[sh];
        for (uint32_t i = 0; i < s->count; i++) {
            uint64_t u = off + (uint64_t)i;
            int R[MAX_W + 1], C[MAX_W + 1];
            uint32_t xb, yb;
            unpack_key(s->keys[i], &g_cfg, R, C, &xb, &yb);
            int act;
            if (pi) act = (int)pi[u];
            else {
                int ax = 0, ay = 0;
                allowed_actions(R, C, &g_cfg, &ax, &ay);
                act = ax ? 0 : 1;
            }
            int c0 = 0, c1 = 0;
            uint64_t k0 = step_dir(R, C, xb, yb, act, 0U, &g_cfg, &c0);
            uint64_t k1 = step_dir(R, C, xb, yb, act, 1U, &g_cfg, &c1);
            uint64_t n0 = global_lookup(k0);
            uint64_t n1 = global_lookup(k1);
            double vn = 0.5 * ((double)c0 + load_v(vin, n0, f32) + (double)c1 + load_v(vin, n1, f32));
            store_v(vout, u, vn, f32);
            double d = vn - load_v(vin, u, f32);
            if (d < mn) mn = d;
            if (d > mx) mx = d;
        }
    }
    pa->lo_diff = mn;
    pa->hi_diff = mx;
    return NULL;
}

typedef struct {
    const void *v0;
    int use_f32;
    uint8_t *pi;
} PolExtractArg;

static void *pol_extract_worker(void *arg) {
    PolExtractArg *pa = (PolExtractArg *)arg;
    const void *v0 = pa->v0;
    int f32 = pa->use_f32;
    uint8_t *pi = pa->pi;
    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        const Shard *s = &shards[sh];
        uint64_t off = shard_offset[sh];
        for (uint32_t i = 0; i < s->count; i++) {
            uint64_t u = off + (uint64_t)i;
            int R[MAX_W + 1], C[MAX_W + 1];
            uint32_t xb, yb;
            unpack_key(s->keys[i], &g_cfg, R, C, &xb, &yb);
            int ax = 0, ay = 0;
            allowed_actions(R, C, &g_cfg, &ax, &ay);
            if (ax && !ay) { pi[u] = 0U; continue; }
            if (ay && !ax) { pi[u] = 1U; continue; }
            int cx0 = 0, cx1 = 0, cy0 = 0, cy1 = 0;
            uint64_t kx0 = step_dir(R, C, xb, yb, 0, 0U, &g_cfg, &cx0);
            uint64_t kx1 = step_dir(R, C, xb, yb, 0, 1U, &g_cfg, &cx1);
            uint64_t ky0 = step_dir(R, C, xb, yb, 1, 0U, &g_cfg, &cy0);
            uint64_t ky1 = step_dir(R, C, xb, yb, 1, 1U, &g_cfg, &cy1);
            double vx = 0.5 * ((double)cx0 + load_v(v0, global_lookup(kx0), f32)
                             + (double)cx1 + load_v(v0, global_lookup(kx1), f32));
            double vy = 0.5 * ((double)cy0 + load_v(v0, global_lookup(ky0), f32)
                             + (double)cy1 + load_v(v0, global_lookup(ky1), f32));
            pi[u] = (vy < vx) ? 1U : 0U;
        }
    }
    return NULL;
}

/* Exact integer Bellman gap scan & damped integer refinement */
typedef struct {
    int64_t S;
    int64_t g_est;
    const uint8_t *pi;
    const int32_t *v_in;
    int32_t *v_out;
    int64_t min_lhs;
    int64_t max_lhs;
} IntCheckArg;

static void *int_gap_worker(void *arg) {
    IntCheckArg *ia = (IntCheckArg *)arg;
    int64_t mn = INT64_MAX, mx = INT64_MIN;
    const uint8_t *pi = ia->pi;
    const int32_t *vi = ia->v_in;
    int64_t S = ia->S;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        const Shard *s = &shards[sh];
        uint64_t off = shard_offset[sh];
        for (uint32_t i = 0; i < s->count; i++) {
            uint64_t u = off + (uint64_t)i;
            int R[MAX_W + 1], C[MAX_W + 1];
            uint32_t xb, yb;
            unpack_key(s->keys[i], &g_cfg, R, C, &xb, &yb);
            int act;
            if (pi) act = (int)pi[u];
            else {
                int ax = 0, ay = 0;
                allowed_actions(R, C, &g_cfg, &ax, &ay);
                act = ax ? 0 : 1;
            }
            int c0 = 0, c1 = 0;
            uint64_t n0 = global_lookup(step_dir(R, C, xb, yb, act, 0U, &g_cfg, &c0));
            uint64_t n1 = global_lookup(step_dir(R, C, xb, yb, act, 1U, &g_cfg, &c1));
            __int128 lhs = (__int128)S * (__int128)(c0 + c1)
                         + (__int128)vi[n0] + (__int128)vi[n1]
                         - 2 * (__int128)vi[u];
            int64_t l64 = (int64_t)lhs;
            if (l64 < mn) mn = l64;
            if (l64 > mx) mx = l64;
        }
    }
    ia->min_lhs = mn;
    ia->max_lhs = mx;
    return NULL;
}

static void *int_damped_jacobi_worker(void *arg) {
    IntCheckArg *ia = (IntCheckArg *)arg;
    const uint8_t *pi = ia->pi;
    const int32_t *vi = ia->v_in;
    int32_t *vo = ia->v_out;
    int64_t S = ia->S;
    int64_t g_est = ia->g_est;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        const Shard *s = &shards[sh];
        uint64_t off = shard_offset[sh];
        for (uint32_t i = 0; i < s->count; i++) {
            uint64_t u = off + (uint64_t)i;
            int R[MAX_W + 1], C[MAX_W + 1];
            uint32_t xb, yb;
            unpack_key(s->keys[i], &g_cfg, R, C, &xb, &yb);
            int act;
            if (pi) act = (int)pi[u];
            else {
                int ax = 0, ay = 0;
                allowed_actions(R, C, &g_cfg, &ax, &ay);
                act = ax ? 0 : 1;
            }
            int c0 = 0, c1 = 0;
            uint64_t n0 = global_lookup(step_dir(R, C, xb, yb, act, 0U, &g_cfg, &c0));
            uint64_t n1 = global_lookup(step_dir(R, C, xb, yb, act, 1U, &g_cfg, &c1));
            __int128 num = 2 * (__int128)vi[u]
                         + (__int128)S * (__int128)(c0 + c1)
                         + (__int128)vi[n0] + (__int128)vi[n1]
                         - (__int128)g_est;
            __int128 q = (num >= 0) ? ((num + 2) / 4) : ((num - 2) / 4);
            vo[u] = (int32_t)q;
        }
    }
    return NULL;
}

/* ===== Compact zero-swap path: deterministic prefix buckets + prefetch batch VI/int + ckpt + sorted merge ===== */
#define PREF_B 16U
#define CKPT_MAGIC 0x433931434B505431ULL /* "C91CKPT1" */

typedef struct {
    uint64_t magic;
    int32_t w;
    int32_t mode;
    uint64_t N_full;
    uint64_t keys_fp;
    uint64_t s_empty_gid;
    int32_t vi_iters;
    int32_t pad;
    double vi_lo;
    double vi_hi;
} CkptHeader;

static uint64_t g_shard_fp[N_SHARDS];

typedef struct {
    uint32_t max_cnt;
} BucketBuildArg;

static void *bucket_build_worker(void *arg) {
    uint32_t max_cnt = ((BucketBuildArg *)arg)->max_cnt;
    uint64_t *tmp = (uint64_t *)malloc((size_t)(max_cnt ? max_cnt : 1U) * sizeof(uint64_t));
    if (!tmp) die("OOM bucket_build tmp");

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        Shard *s = &shards[sh];
        uint32_t n = s->count;
        int b = 8;
        while (b < 20 && (((uint64_t)1U << b) * 8ULL) < (uint64_t)n) b++;
        uint32_t nb = 1U << b;
        s->bucket_shift = 56 - b;
        s->bucket_mask = nb - 1U;
        uint32_t *off = (uint32_t *)calloc((size_t)nb + 1U, sizeof(uint32_t));
        if (!off) die("OOM bucket_off");

        for (uint32_t i = 0; i < n; i++) {
            uint64_t h = hash_u64(s->keys[i]);
            uint32_t bk = (uint32_t)((h >> s->bucket_shift) & s->bucket_mask);
            off[bk + 1U]++;
        }
        for (uint32_t bk = 0; bk < nb; bk++) off[bk + 1U] += off[bk];

        memcpy(tmp, s->keys, (size_t)n * sizeof(uint64_t));
        uint32_t *cur = (uint32_t *)malloc((size_t)nb * sizeof(uint32_t));
        if (!cur) die("OOM bucket cur");
        memcpy(cur, off, (size_t)nb * sizeof(uint32_t));
        for (uint32_t i = 0; i < n; i++) {
            uint64_t k = tmp[i];
            uint32_t bk = (uint32_t)((hash_u64(k) >> s->bucket_shift) & s->bucket_mask);
            s->keys[cur[bk]++] = k;
        }
        free(cur);

        /* Deterministic bucket order regardless of BFS thread schedule */
        for (uint32_t bk = 0; bk < nb; bk++) {
            uint32_t beg = off[bk], end = off[bk + 1U];
            for (uint32_t i = beg + 1U; i < end; i++) {
                uint64_t kv = s->keys[i];
                uint32_t j = i;
                while (j > beg && s->keys[j - 1U] > kv) {
                    s->keys[j] = s->keys[j - 1U];
                    j--;
                }
                s->keys[j] = kv;
            }
        }

        uint64_t fp = 0x123456789ABCDEF0ULL ^ ((uint64_t)sh * 0x9e3779b97f4a7c15ULL);
        for (uint32_t i = 0; i < n; i++) {
            fp = hash_u64(fp ^ s->keys[i]);
        }
        g_shard_fp[sh] = fp;
        s->bucket_off = off;
    }
    free(tmp);
    return NULL;
}

typedef struct {
    const float *f_in;
    float *f_out;
    const int32_t *i_in;
    int32_t *i_out;
    float shift_f;
    double lo_diff;
    double hi_diff;
    double min_v;
    double max_v;
    int64_t S;
    int64_t g_est;
    int32_t shift_i;
    int32_t min_i;
    int32_t max_i;
    int64_t min_lhs;
    int64_t max_lhs;
} GSArg;

static inline int strict_lex_action(const int *R, const int *C, const Cfg *cfg) {
    int ax = 0, ay = 0;
    allowed_actions(R, C, cfg, &ax, &ay);
    return ax ? 0 : 1;
}

typedef struct {
    uint64_t key[2];
    uint32_t sh[2];
    uint32_t bk[2];
    uint32_t beg[2];
    uint32_t end[2];
    uint64_t gid[2];
    int c[2];
} PrefItem;

static inline void batch_stage1_2_keys(const Shard *s, uint32_t i0, uint32_t cnt, PrefItem *batch) {
    for (uint32_t q = 0; q < cnt; q++) {
        int R[MAX_W + 1], C[MAX_W + 1];
        uint32_t xb, yb;
        unpack_key(s->keys[i0 + q], &g_cfg, R, C, &xb, &yb);
        int act = strict_lex_action(R, C, &g_cfg);
        for (int d = 0; d < 2; d++) {
            int cost = 0;
            uint64_t key = step_dir(R, C, xb, yb, act, (uint32_t)d, &g_cfg, &cost);
            uint64_t h = hash_u64(key);
            uint32_t dst = (uint32_t)(h >> 56);
            const Shard *ds = &shards[dst];
            uint32_t bk = (uint32_t)((h >> ds->bucket_shift) & ds->bucket_mask);
            batch[q].c[d] = cost;
            batch[q].key[d] = key;
            batch[q].sh[d] = dst;
            batch[q].bk[d] = bk;
            __builtin_prefetch(&ds->bucket_off[bk], 0, 1);
        }
    }
    for (uint32_t q = 0; q < cnt; q++) {
        for (int d = 0; d < 2; d++) {
            const Shard *ds = &shards[batch[q].sh[d]];
            uint32_t bk = batch[q].bk[d];
            uint32_t beg = ds->bucket_off[bk];
            uint32_t end = ds->bucket_off[bk + 1U];
            batch[q].beg[d] = beg;
            batch[q].end[d] = end;
            if (beg < end) {
                __builtin_prefetch(&ds->keys[beg], 0, 1);
                if (end - beg > 8U) __builtin_prefetch(&ds->keys[beg + 8U], 0, 1);
            }
        }
    }
}

static inline void batch_stage3_scan(uint32_t cnt, PrefItem *batch, const void *v_arr, size_t elem_sz) {
    const char *base = (const char *)v_arr;
    for (uint32_t q = 0; q < cnt; q++) {
        for (int d = 0; d < 2; d++) {
            uint32_t dst = batch[q].sh[d];
            const uint64_t *dkeys = shards[dst].keys;
            uint64_t target = batch[q].key[d];
            uint32_t beg = batch[q].beg[d], end = batch[q].end[d];
            uint32_t id = UINT32_MAX;
            for (uint32_t j = beg; j < end; j++) {
                if (dkeys[j] == target) { id = j; break; }
            }
            assert(id != UINT32_MAX);
            uint64_t gid = shard_offset[dst] + (uint64_t)id;
            batch[q].gid[d] = gid;
            __builtin_prefetch(base + gid * elem_sz, 0, 1);
        }
    }
}

static void *vi_slex_f32_worker(void *arg) {
    GSArg *ga = (GSArg *)arg;
    const float *vin = ga->f_in;
    float *vout = ga->f_out;
    double mn = 1e100, mx = -1e100;
    PrefItem batch[PREF_B];

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        const Shard *s = &shards[sh];
        uint64_t off = shard_offset[sh];
        uint32_t n = s->count;
        for (uint32_t i0 = 0; i0 < n; i0 += PREF_B) {
            uint32_t cnt = (i0 + PREF_B <= n) ? PREF_B : (n - i0);
            batch_stage1_2_keys(s, i0, cnt, batch);
            batch_stage3_scan(cnt, batch, vin, sizeof(float));
            for (uint32_t q = 0; q < cnt; q++) {
                uint64_t u = off + (uint64_t)(i0 + q);
                double vn = 0.5 * ((double)batch[q].c[0] + (double)vin[batch[q].gid[0]]
                                 + (double)batch[q].c[1] + (double)vin[batch[q].gid[1]]);
                vout[u] = (float)vn;
                double d = vn - (double)vin[u];
                if (d < mn) mn = d;
                if (d > mx) mx = d;
            }
        }
    }
    ga->lo_diff = mn;
    ga->hi_diff = mx;
    return NULL;
}

static void *sub_f32_plain_worker(void *arg) {
    GSArg *ga = (GSArg *)arg;
    float *vout = ga->f_out;
    float shf = ga->shift_f;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        uint64_t off = shard_offset[sh];
        uint32_t cnt = shards[sh].count;
        for (uint32_t i = 0; i < cnt; i++) {
            vout[off + (uint64_t)i] -= shf;
        }
    }
    return NULL;
}

static void *minmax_f32_plain_worker(void *arg) {
    GSArg *ga = (GSArg *)arg;
    const float *vin = ga->f_in;
    double mn = 1e100, mx = -1e100;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        uint64_t off = shard_offset[sh];
        uint32_t cnt = shards[sh].count;
        for (uint32_t i = 0; i < cnt; i++) {
            double val = (double)vin[off + (uint64_t)i];
            if (val < mn) mn = val;
            if (val > mx) mx = val;
        }
    }
    ga->min_v = mn;
    ga->max_v = mx;
    return NULL;
}

static void *quantize_f32_to_i32_worker(void *arg) {
    GSArg *ga = (GSArg *)arg;
    const float *vin = ga->f_in;
    int32_t *iout = ga->i_out;
    double mv = ga->min_v;
    int64_t S = ga->S;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        uint64_t off = shard_offset[sh];
        uint32_t cnt = shards[sh].count;
        for (uint32_t i = 0; i < cnt; i++) {
            uint64_t u = off + (uint64_t)i;
            int64_t q = llround(((double)vin[u] - mv) * (double)S);
            assert(q >= INT32_MIN && q <= INT32_MAX);
            iout[u] = (int32_t)q;
        }
    }
    return NULL;
}

static void *int_gap_compact_worker(void *arg) {
    GSArg *ga = (GSArg *)arg;
    const int32_t *vi = ga->i_in;
    int64_t S = ga->S;
    int64_t mn = INT64_MAX, mx = INT64_MIN;
    PrefItem batch[PREF_B];

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        const Shard *s = &shards[sh];
        uint64_t off = shard_offset[sh];
        uint32_t n = s->count;
        for (uint32_t i0 = 0; i0 < n; i0 += PREF_B) {
            uint32_t cnt = (i0 + PREF_B <= n) ? PREF_B : (n - i0);
            batch_stage1_2_keys(s, i0, cnt, batch);
            batch_stage3_scan(cnt, batch, vi, sizeof(int32_t));
            for (uint32_t q = 0; q < cnt; q++) {
                uint64_t u = off + (uint64_t)(i0 + q);
                __int128 lhs = (__int128)S * (__int128)(batch[q].c[0] + batch[q].c[1])
                             + (__int128)vi[batch[q].gid[0]] + (__int128)vi[batch[q].gid[1]]
                             - 2 * (__int128)vi[u];
                int64_t l64 = (int64_t)lhs;
                if (l64 < mn) mn = l64;
                if (l64 > mx) mx = l64;
            }
        }
    }
    ga->min_lhs = mn;
    ga->max_lhs = mx;
    return NULL;
}

static void *int_jacobi_compact_worker(void *arg) {
    GSArg *ga = (GSArg *)arg;
    const int32_t *vi = ga->i_in;
    int32_t *vo = ga->i_out;
    int64_t S = ga->S;
    int64_t g_est = ga->g_est;
    PrefItem batch[PREF_B];

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        const Shard *s = &shards[sh];
        uint64_t off = shard_offset[sh];
        uint32_t n = s->count;
        for (uint32_t i0 = 0; i0 < n; i0 += PREF_B) {
            uint32_t cnt = (i0 + PREF_B <= n) ? PREF_B : (n - i0);
            batch_stage1_2_keys(s, i0, cnt, batch);
            batch_stage3_scan(cnt, batch, vi, sizeof(int32_t));
            for (uint32_t q = 0; q < cnt; q++) {
                uint64_t u = off + (uint64_t)(i0 + q);
                __int128 num = 2 * (__int128)vi[u]
                             + (__int128)S * (__int128)(batch[q].c[0] + batch[q].c[1])
                             + (__int128)vi[batch[q].gid[0]] + (__int128)vi[batch[q].gid[1]]
                             - (__int128)g_est;
                __int128 upd = (num >= 0) ? ((num + 2) / 4) : ((num - 2) / 4);
                int64_t nv = (int64_t)upd;
                assert(nv >= INT32_MIN && nv <= INT32_MAX);
                vo[u] = (int32_t)nv;
            }
        }
    }
    return NULL;
}

static void *sub_i32_plain_worker(void *arg) {
    GSArg *ga = (GSArg *)arg;
    int32_t *io = ga->i_out;
    int32_t shi = ga->shift_i;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        uint64_t off = shard_offset[sh];
        uint32_t cnt = shards[sh].count;
        for (uint32_t i = 0; i < cnt; i++) {
            uint64_t u = off + (uint64_t)i;
            io[u] = (int32_t)((int64_t)io[u] - (int64_t)shi);
        }
    }
    return NULL;
}

static void *minmax_i32_plain_worker(void *arg) {
    GSArg *ga = (GSArg *)arg;
    const int32_t *vi = ga->i_in;
    int32_t mn = INT32_MAX, mx = INT32_MIN;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        uint64_t off = shard_offset[sh];
        uint32_t cnt = shards[sh].count;
        for (uint32_t i = 0; i < cnt; i++) {
            int32_t x = vi[off + (uint64_t)i];
            if (x < mn) mn = x;
            if (x > mx) mx = x;
        }
    }
    ga->min_i = mn;
    ga->max_i = mx;
    return NULL;
}

typedef struct {
    uint64_t k;
    int32_t v;
} KV;

static int cmp_kv(const void *a, const void *b) {
    uint64_t ka = ((const KV *)a)->k;
    uint64_t kb = ((const KV *)b)->k;
    return (ka < kb) ? -1 : (ka > kb ? 1 : 0);
}

typedef struct {
    uint32_t max_cnt;
    int32_t *v_int;
} SortKVArg;

static void *sort_kv_worker(void *arg) {
    SortKVArg *sa = (SortKVArg *)arg;
    KV *tmp = (KV *)malloc((size_t)(sa->max_cnt ? sa->max_cnt : 1U) * sizeof(KV));
    if (!tmp) die("OOM sort_kv_worker tmp");
    int32_t *vi = sa->v_int;

    for (;;) {
        uint32_t sh = atomic_fetch_add(&g_work_sh, 1U);
        if (sh >= N_SHARDS) break;
        Shard *s = &shards[sh];
        uint32_t n = s->count;
        if (n <= 1U) continue;
        uint64_t off = shard_offset[sh];
        for (uint32_t i = 0; i < n; i++) {
            tmp[i].k = s->keys[i];
            tmp[i].v = vi[off + (uint64_t)i];
        }
        qsort(tmp, (size_t)n, sizeof(KV), cmp_kv);
        for (uint32_t i = 0; i < n; i++) {
            s->keys[i] = tmp[i].k;
            vi[off + (uint64_t)i] = tmp[i].v;
        }
    }
    free(tmp);
    return NULL;
}

static inline void heap_sift_down(uint16_t *heap, int hn, const uint32_t *pos, int idx) {
    uint16_t sh0 = heap[idx];
    uint64_t k0 = shards[sh0].keys[pos[sh0]];
    for (;;) {
        int c = 2 * idx + 1;
        if (c >= hn) break;
        int best = c;
        uint64_t kb = shards[heap[c]].keys[pos[heap[c]]];
        if (c + 1 < hn) {
            uint64_t kr = shards[heap[c + 1]].keys[pos[heap[c + 1]]];
            if (kr < kb) { best = c + 1; kb = kr; }
        }
        if (k0 <= kb) break;
        heap[idx] = heap[best];
        idx = best;
    }
    heap[idx] = sh0;
}

static void export_sorted_merge_u64(const char *out_path, int w, int mode, uint64_t N_closed,
                                    int64_t S, int64_t gap, const int32_t *v_int, int threads) {
    /* Free prefix buckets before allocating temporary sort scratch */
    for (int sh = 0; sh < N_SHARDS; sh++) {
        free(shards[sh].bucket_off);
        shards[sh].bucket_off = NULL;
    }
    uint32_t max_cnt = 0;
    for (int sh = 0; sh < N_SHARDS; sh++) {
        if (shards[sh].count > max_cnt) max_cnt = shards[sh].count;
    }
    int sthreads = threads < 6 ? threads : 6;
    if (sthreads < 1) sthreads = 1;
    pthread_t *stids = (pthread_t *)calloc((size_t)sthreads, sizeof(pthread_t));
    SortKVArg sa = { max_cnt, (int32_t *)(uintptr_t)v_int };
    atomic_store(&g_work_sh, 0U);
    for (int t = 0; t < sthreads; t++) pthread_create(&stids[t], NULL, sort_kv_worker, &sa);
    for (int t = 0; t < sthreads; t++) pthread_join(stids[t], NULL);
    free(stids);

    FILE *fp = fopen(out_path, "wb");
    if (!fp) die("Cannot open output file");
    U64Header hdr;
    hdr.magic = CERT_U64_MAGIC;
    hdr.w = w;
    hdr.mode = mode;
    hdr.N_closed = N_closed;
    hdr.S = S;
    hdr.gap = gap;
    hdr.flags = 0ULL; /* MODE_STRICT_LEX has implicit policy */
    if (fwrite(&hdr, sizeof(hdr), 1, fp) != 1) die("Write hdr fail");

    const size_t BUF_CAP = 1U << 21; /* 16 MB for keys, 8 MB for int32 */
    uint64_t *kbuf = (uint64_t *)malloc(BUF_CAP * sizeof(uint64_t));
    int32_t *vbuf = (int32_t *)malloc(BUF_CAP * sizeof(int32_t));
    if (!kbuf || !vbuf) die("OOM export buffers");

    uint32_t pos[N_SHARDS];
    uint16_t heap[N_SHARDS];

    /* Pass A: 256-way merge keys */
    memset(pos, 0, sizeof(pos));
    int hn = 0;
    for (int sh = 0; sh < N_SHARDS; sh++) {
        if (shards[sh].count > 0) heap[hn++] = (uint16_t)sh;
    }
    for (int i = hn / 2 - 1; i >= 0; i--) heap_sift_down(heap, hn, pos, i);

    size_t kb = 0;
    uint64_t prev_k = 0, emitted_k = 0;
    while (hn > 0) {
        uint16_t sh = heap[0];
        uint64_t k = shards[sh].keys[pos[sh]++];
        assert(emitted_k == 0 || k > prev_k);
        prev_k = k;
        emitted_k++;
        kbuf[kb++] = k;
        if (kb == BUF_CAP) {
            if (fwrite(kbuf, sizeof(uint64_t), kb, fp) != kb) die("Write keys fail");
            kb = 0;
        }
        if (pos[sh] < shards[sh].count) heap_sift_down(heap, hn, pos, 0);
        else {
            heap[0] = heap[--hn];
            if (hn > 0) heap_sift_down(heap, hn, pos, 0);
        }
    }
    if (kb > 0 && fwrite(kbuf, sizeof(uint64_t), kb, fp) != kb) die("Write keys tail fail");
    assert(emitted_k == N_closed);

    /* Pass B: 256-way merge v_int in identical key order */
    memset(pos, 0, sizeof(pos));
    hn = 0;
    for (int sh = 0; sh < N_SHARDS; sh++) {
        if (shards[sh].count > 0) heap[hn++] = (uint16_t)sh;
    }
    for (int i = hn / 2 - 1; i >= 0; i--) heap_sift_down(heap, hn, pos, i);

    size_t vb = 0;
    uint64_t emitted_v = 0;
    while (hn > 0) {
        uint16_t sh = heap[0];
        uint32_t p = pos[sh]++;
        vbuf[vb++] = v_int[shard_offset[sh] + (uint64_t)p];
        emitted_v++;
        if (vb == BUF_CAP) {
            if (fwrite(vbuf, sizeof(int32_t), vb, fp) != vb) die("Write v fail");
            vb = 0;
        }
        if (pos[sh] < shards[sh].count) heap_sift_down(heap, hn, pos, 0);
        else {
            heap[0] = heap[--hn];
            if (hn > 0) heap_sift_down(heap, hn, pos, 0);
        }
    }
    if (vb > 0 && fwrite(vbuf, sizeof(int32_t), vb, fp) != vb) die("Write v tail fail");
    assert(emitted_v == N_closed);

    free(kbuf);
    free(vbuf);
    fclose(fp);
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static void print_ceil_dec(int64_t gap, int64_t S, int d) {
    __int128 sc = 1;
    for (int i = 0; i < d; i++) sc *= 10;
    __int128 q = ((__int128)gap * sc + S - 1) / S;
    printf("%lld.%0*lld", (long long)(q / sc), d, (long long)(q % sc));
}

int main(int argc, char **argv) {
    int w = 4;
    int mode = MODE_FULL;
    int threads = 28;
    int max_iters = 400;
    int64_t S = 100000000LL;
    int use_f32 = 0;
    int compact_vi = 0;
    double vi_tol_opt = -1.0;
    const char *ckpt_path = NULL;
    uint64_t est_total = 100000ULL;
    const char *out_path = NULL;
    int verbose = 1;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-w") == 0 && i + 1 < argc) w = atoi(argv[++i]);
        else if (strcmp(argv[i], "-m") == 0 && i + 1 < argc) {
            const char *ms = argv[++i];
            if (strcmp(ms, "full") == 0 || strcmp(ms, "0") == 0) mode = MODE_FULL;
            else if (strcmp(ms, "lex1") == 0 || strcmp(ms, "1") == 0) mode = MODE_LEX1;
            else if (strcmp(ms, "lex2") == 0 || strcmp(ms, "2") == 0) mode = MODE_LEX2;
            else if (strcmp(ms, "strict_lex") == 0 || strcmp(ms, "3") == 0) mode = MODE_STRICT_LEX;
            else die("Invalid -m mode");
        }
        else if (strcmp(argv[i], "-t") == 0 && i + 1 < argc) threads = atoi(argv[++i]);
        else if (strcmp(argv[i], "-i") == 0 && i + 1 < argc) max_iters = atoi(argv[++i]);
        else if (strcmp(argv[i], "-S") == 0 && i + 1 < argc) S = atoll(argv[++i]);
        else if (strcmp(argv[i], "-E") == 0 && i + 1 < argc) est_total = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "-M") == 0 && i + 1 < argc) g_max_states = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--f32") == 0) use_f32 = 1;
        else if (strcmp(argv[i], "--compact-vi") == 0) compact_vi = 1;
        else if (strcmp(argv[i], "--vi-tol") == 0 && i + 1 < argc) {
            vi_tol_opt = atof(argv[++i]);
            if (vi_tol_opt <= 0.0) die("--vi-tol must be positive");
        }
        else if (strcmp(argv[i], "--ckpt") == 0 && i + 1 < argc) ckpt_path = argv[++i];
        else if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) out_path = argv[++i];
        else if (strcmp(argv[i], "-q") == 0) verbose = 0;
        else {
            fprintf(stderr, "Usage: %s -w width -m full|lex1|lex2|strict_lex [-t threads] [-i iters] [-S scale] [-E est_states] [-M max_states] [--f32] [--compact-vi] [--vi-tol tol] [--ckpt file] [-o cert.bin]\n", argv[0]);
            return 1;
        }
    }

    if (w < 2 || w > MAX_W) die("w must be in [2, 10]");
    if (compact_vi && (mode != MODE_STRICT_LEX || !use_f32)) {
        die("--compact-vi requires -m strict_lex and --f32");
    }
    if (threads < 1) threads = 1;
    if (threads > 64) threads = 64;
    g_threads = threads;
    g_cfg.w = w;
    g_cfg.mode = mode;
    g_cfg.mask_bits = (1U << w) - 1U;
    g_cfg.shift_side = 3 * w;

    double t_start = now_sec();
    uint64_t N_full = run_sharded_bfs(est_total, verbose);
    double t_bfs = now_sec() - t_start;
    if (verbose) {
        fprintf(stderr, "[w=%d mode=%d f32=%d] BFS done: N_full=%llu in %.2fs (RSS=%.1f MB)\n",
                w, mode, use_f32, (unsigned long long)N_full, t_bfs, peak_rss_mb());
        fflush(stderr);
    }

    int R0[MAX_W + 1], C0[MAX_W + 1];
    R0[0] = 0; C0[0] = 0;
    for (int k = 1; k <= w; k++) { R0[k] = INF_VAL; C0[k] = INF_VAL; }
    uint64_t s_empty_key = canonicalize(R0, C0, 0, 0, &g_cfg);

    if (compact_vi) {
        /* Step A: Free hash tables, trim keys, build deterministic sorted prefix buckets */
        uint32_t max_cnt = 0;
        for (int sh = 0; sh < N_SHARDS; sh++) {
            free(shards[sh].ht);
            shards[sh].ht = NULL;
            shards[sh].ht_cap = 0;
            if (shards[sh].count > 0 && shards[sh].count < shards[sh].cap) {
                uint64_t *nk = (uint64_t *)realloc(shards[sh].keys, (size_t)shards[sh].count * sizeof(uint64_t));
                if (nk) shards[sh].keys = nk;
                shards[sh].cap = shards[sh].count;
            }
            if (shards[sh].count > max_cnt) max_cnt = shards[sh].count;
        }

        int bthreads = threads < 6 ? threads : 6;
        if (bthreads < 1) bthreads = 1;
        pthread_t *btids = (pthread_t *)calloc((size_t)bthreads, sizeof(pthread_t));
        BucketBuildArg barg = { max_cnt };
        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < bthreads; t++) pthread_create(&btids[t], NULL, bucket_build_worker, &barg);
        for (int t = 0; t < bthreads; t++) pthread_join(btids[t], NULL);
        free(btids);

        uint64_t keys_fp = 0xCAFEBABE12345678ULL;
        for (int sh = 0; sh < N_SHARDS; sh++) keys_fp = hash_u64(keys_fp ^ g_shard_fp[sh]);
        uint64_t s_empty_gid = global_lookup(s_empty_key);
        if (verbose) {
            fprintf(stderr, "[compact-vi] Prefix buckets ready fp=%016llx (curr_RSS=%.1f MB, peak_RSS=%.1f MB)\n",
                    (unsigned long long)keys_fp, curr_rss_mb(), peak_rss_mb());
            fflush(stderr);
        }

        /* Step B/C: Synchronous float Jacobi over prefix buckets (+ atomic checkpoint resume/save) */
        void *buf0 = calloc((size_t)N_full, sizeof(float));
        void *buf1 = malloc((size_t)N_full * sizeof(float));
        if (!buf0 || !buf1) die("OOM compact-vi vectors");
        float *v0 = (float *)buf0;
        float *v1 = (float *)buf1;
        pthread_t *tids = (pthread_t *)calloc((size_t)threads, sizeof(pthread_t));
        GSArg *gargs = (GSArg *)calloc((size_t)threads, sizeof(GSArg));

        double vi_lo = 0.0, vi_hi = 0.0;
        int start_it = 0, vi_iters = 0;
        double vi_tol = (vi_tol_opt > 0.0) ? vi_tol_opt : 5e-6;

        if (ckpt_path) {
            FILE *cfp = fopen(ckpt_path, "rb");
            if (cfp) {
                CkptHeader ch;
                if (fread(&ch, sizeof(ch), 1, cfp) != 1 || ch.magic != CKPT_MAGIC ||
                    ch.w != w || ch.mode != mode || ch.N_full != N_full ||
                    ch.keys_fp != keys_fp || ch.s_empty_gid != s_empty_gid) {
                    fclose(cfp);
                    die("Incompatible checkpoint header");
                }
                const size_t CHUNK = 1U << 22; /* 4M floats = 16 MB */
                uint64_t done_rd = 0;
                while (done_rd < N_full) {
                    size_t want = (N_full - done_rd > CHUNK) ? CHUNK : (size_t)(N_full - done_rd);
                    if (fread(v0 + done_rd, sizeof(float), want, cfp) != want) die("Read ckpt v0 fail");
                    done_rd += want;
                }
                fclose(cfp);
                start_it = ch.vi_iters;
                vi_iters = ch.vi_iters;
                vi_lo = ch.vi_lo;
                vi_hi = ch.vi_hi;
                if (verbose) {
                    fprintf(stderr, "[compact-vi] Resumed from %s at it=%d (2*lo=%.8f 2*hi=%.8f span=%.2e)\n",
                            ckpt_path, vi_iters, 2.0 * vi_lo, 2.0 * vi_hi, 2.0 * (vi_hi - vi_lo));
                    fflush(stderr);
                }
            }
        }

        if (!(start_it > 0 && 2.0 * (vi_hi - vi_lo) < vi_tol)) {
            for (int it = start_it; it < max_iters; it++) {
                atomic_store(&g_work_sh, 0U);
                for (int t = 0; t < threads; t++) {
                    gargs[t].f_in = v0;
                    gargs[t].f_out = v1;
                    pthread_create(&tids[t], NULL, vi_slex_f32_worker, &gargs[t]);
                }
                vi_lo = 1e100; vi_hi = -1e100;
                for (int t = 0; t < threads; t++) {
                    pthread_join(tids[t], NULL);
                    if (gargs[t].lo_diff < vi_lo) vi_lo = gargs[t].lo_diff;
                    if (gargs[t].hi_diff > vi_hi) vi_hi = gargs[t].hi_diff;
                }
                float base = v1[s_empty_gid];
                atomic_store(&g_work_sh, 0U);
                for (int t = 0; t < threads; t++) {
                    gargs[t].f_out = v1;
                    gargs[t].shift_f = base;
                    pthread_create(&tids[t], NULL, sub_f32_plain_worker, &gargs[t]);
                }
                for (int t = 0; t < threads; t++) pthread_join(tids[t], NULL);

                float *tmp = v0; v0 = v1; v1 = tmp;
                vi_iters = it + 1;
                int done = (2.0 * (vi_hi - vi_lo) < vi_tol);
                if (verbose && (vi_iters == 1 || vi_iters % 10 == 0 || done || vi_iters == max_iters)) {
                    fprintf(stderr, "  Compact-VI it=%d 2*lo=%.8f 2*hi=%.8f span=%.2e (%.1fs, curr_RSS=%.1f MB, peak_RSS=%.1f MB)\n",
                            vi_iters, 2.0 * vi_lo, 2.0 * vi_hi, 2.0 * (vi_hi - vi_lo),
                            now_sec() - t_start, curr_rss_mb(), peak_rss_mb());
                    fflush(stderr);
                }
                if (ckpt_path && !done && (vi_iters % 50 == 0)) {
                    size_t clen = strlen(ckpt_path);
                    char *tmp_path = (char *)malloc(clen + 8);
                    if (!tmp_path) die("OOM tmp_path");
                    snprintf(tmp_path, clen + 8, "%s.tmp", ckpt_path);
                    FILE *cfp = fopen(tmp_path, "wb");
                    if (!cfp) die("Cannot open ckpt tmp file");
                    CkptHeader ch = { CKPT_MAGIC, w, mode, N_full, keys_fp, s_empty_gid, vi_iters, 0, vi_lo, vi_hi };
                    if (fwrite(&ch, sizeof(ch), 1, cfp) != 1) die("Write ckpt hdr fail");
                    const size_t CHUNK = 1U << 22;
                    uint64_t done_wr = 0;
                    while (done_wr < N_full) {
                        size_t want = (N_full - done_wr > CHUNK) ? CHUNK : (size_t)(N_full - done_wr);
                        if (fwrite(v0 + done_wr, sizeof(float), want, cfp) != want) die("Write ckpt v0 fail");
                        done_wr += want;
                    }
                    if (fflush(cfp) != 0 || fclose(cfp) != 0) die("Close ckpt tmp fail");
                    if (rename(tmp_path, ckpt_path) != 0) die("Rename ckpt fail");
                    free(tmp_path);
                    if (verbose) {
                        fprintf(stderr, "[compact-vi] Saved checkpoint %s at it=%d (%.1fs)\n",
                                ckpt_path, vi_iters, now_sec() - t_start);
                        fflush(stderr);
                    }
                }
                if (done) break;
            }
        }

        /* Step D/E: Synchronous quantized damped integer Jacobi using already-allocated buf0/buf1 (zero extra peak RAM, 100% deterministic) */
        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < threads; t++) {
            gargs[t].f_in = v0;
            pthread_create(&tids[t], NULL, minmax_f32_plain_worker, &gargs[t]);
        }
        double min_v = 1e100, max_v = -1e100;
        for (int t = 0; t < threads; t++) {
            pthread_join(tids[t], NULL);
            if (gargs[t].min_v < min_v) min_v = gargs[t].min_v;
            if (gargs[t].max_v > max_v) max_v = gargs[t].max_v;
        }
        assert((max_v - min_v) * (double)S < 2.0e9);

        int32_t *i0 = (int32_t *)(void *)v1;
        int32_t *i1 = (int32_t *)(void *)v0;
        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < threads; t++) {
            gargs[t].f_in = v0;
            gargs[t].i_out = i0;
            gargs[t].min_v = min_v;
            gargs[t].S = S;
            pthread_create(&tids[t], NULL, quantize_f32_to_i32_worker, &gargs[t]);
        }
        for (int t = 0; t < threads; t++) pthread_join(tids[t], NULL);

        int64_t min_lhs = 0, max_lhs = 0;
        for (int pass = 0; pass <= 25; pass++) {
            atomic_store(&g_work_sh, 0U);
            for (int t = 0; t < threads; t++) {
                gargs[t].i_in = i0;
                gargs[t].S = S;
                pthread_create(&tids[t], NULL, int_gap_compact_worker, &gargs[t]);
            }
            min_lhs = INT64_MAX; max_lhs = INT64_MIN;
            for (int t = 0; t < threads; t++) {
                pthread_join(tids[t], NULL);
                if (gargs[t].min_lhs < min_lhs) min_lhs = gargs[t].min_lhs;
                if (gargs[t].max_lhs > max_lhs) max_lhs = gargs[t].max_lhs;
            }
            if (pass == 0 && verbose) {
                fprintf(stderr, "  Int pass 0: [min_lhs, max_lhs] = [%lld, %lld] (spread=%lld)\n",
                        (long long)min_lhs, (long long)max_lhs, (long long)(max_lhs - min_lhs));
                fflush(stderr);
            }
            if (max_lhs - min_lhs <= 2 || pass == 25) break;

            int64_t g_est = (min_lhs + max_lhs) / 2;
            atomic_store(&g_work_sh, 0U);
            for (int t = 0; t < threads; t++) {
                gargs[t].i_in = i0;
                gargs[t].i_out = i1;
                gargs[t].S = S;
                gargs[t].g_est = g_est;
                pthread_create(&tids[t], NULL, int_jacobi_compact_worker, &gargs[t]);
            }
            for (int t = 0; t < threads; t++) pthread_join(tids[t], NULL);

            int32_t anchor = i1[s_empty_gid];
            atomic_store(&g_work_sh, 0U);
            for (int t = 0; t < threads; t++) {
                gargs[t].i_out = i1;
                gargs[t].shift_i = anchor;
                pthread_create(&tids[t], NULL, sub_i32_plain_worker, &gargs[t]);
            }
            for (int t = 0; t < threads; t++) pthread_join(tids[t], NULL);

            int32_t *swp = i0; i0 = i1; i1 = swp;
        }

        /* Free spare vector before 6-thread shard sort + sorted merge export */
        free(i1); i1 = NULL;
        if (verbose) {
            fprintf(stderr, "[compact-vi] Freed spare int vector (curr_RSS=%.1f MB, peak_RSS=%.1f MB)\n",
                    curr_rss_mb(), peak_rss_mb());
            fflush(stderr);
        }

        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < threads; t++) {
            gargs[t].i_in = i0;
            pthread_create(&tids[t], NULL, minmax_i32_plain_worker, &gargs[t]);
        }
        int32_t v_min_i = INT32_MAX, v_max_i = INT32_MIN;
        for (int t = 0; t < threads; t++) {
            pthread_join(tids[t], NULL);
            if (gargs[t].min_i < v_min_i) v_min_i = gargs[t].min_i;
            if (gargs[t].max_i > v_max_i) v_max_i = gargs[t].max_i;
        }
        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < threads; t++) {
            gargs[t].i_out = i0;
            gargs[t].shift_i = v_min_i;
            pthread_create(&tids[t], NULL, sub_i32_plain_worker, &gargs[t]);
        }
        for (int t = 0; t < threads; t++) pthread_join(tids[t], NULL);

        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < threads; t++) {
            gargs[t].i_in = i0;
            gargs[t].S = S;
            pthread_create(&tids[t], NULL, int_gap_compact_worker, &gargs[t]);
        }
        min_lhs = INT64_MAX; max_lhs = INT64_MIN;
        for (int t = 0; t < threads; t++) {
            pthread_join(tids[t], NULL);
            if (gargs[t].min_lhs < min_lhs) min_lhs = gargs[t].min_lhs;
            if (gargs[t].max_lhs > max_lhs) max_lhs = gargs[t].max_lhs;
        }
        int64_t gap = max_lhs;
        assert(gap > 0);

        uint64_t g_red = gcd_u64((uint64_t)gap, (uint64_t)S);
        double t_tot = now_sec() - t_start;
        printf("RESULT w=%d mode=%d f32=%d compact_vi=1 N_full=%llu N_closed=%llu (100.00%%) ",
               w, mode, use_f32, (unsigned long long)N_full, (unsigned long long)N_full);
        printf("vi_it=%d 2*vi_hi=%.8f pe_it=%d 2*pe_hi=%.9f S=%lld gap=%lld spread=%lld rat=%llu/%llu UB_9dp=",
               vi_iters, 2.0 * vi_hi, vi_iters, 2.0 * vi_hi, (long long)S, (long long)gap,
               (long long)(max_lhs - min_lhs),
               (unsigned long long)((uint64_t)gap / g_red),
               (unsigned long long)((uint64_t)S / g_red));
        print_ceil_dec(gap, S, 9);
        printf(" v_span=[0,%lld] time=%.2fs curr_rss=%.1fMB peak_rss=%.1fMB\n",
               (long long)((int64_t)v_max_i - (int64_t)v_min_i), t_tot, curr_rss_mb(), peak_rss_mb());
        fflush(stdout);

        if (out_path) {
            export_sorted_merge_u64(out_path, w, mode, N_full, S, gap, i0, threads);
            if (verbose) {
                fprintf(stderr, "Wrote sorted certificate to %s (%.1fs, curr_rss=%.1f MB, peak_rss=%.1f MB)\n",
                        out_path, now_sec() - t_start, curr_rss_mb(), peak_rss_mb());
                fflush(stderr);
            }
        }
        free(i0); free(gargs); free(tids);
        for (int sh = 0; sh < N_SHARDS; sh++) {
            free(shards[sh].bucket_off);
            shards[sh].bucket_off = NULL;
            free(shards[sh].keys);
        }
        return 0;
    }

    uint64_t s_empty_gid = global_lookup(s_empty_key);

    pthread_t *tids = (pthread_t *)calloc((size_t)threads, sizeof(pthread_t));
    size_t vsize = use_f32 ? sizeof(float) : sizeof(double);
    void *v0 = calloc((size_t)N_full, vsize);
    void *v1 = malloc((size_t)N_full * vsize);
    if (!v0 || !v1) die("OOM VI vectors");

    double vi_lo = 0.0, vi_hi = 0.0;
    int vi_iters = 0;
    VIArg *vargs = (VIArg *)calloc((size_t)threads, sizeof(VIArg));
    double vi_tol = use_f32 ? 5e-6 : 1e-8;

    for (int it = 0; it < max_iters; it++) {
        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < threads; t++) {
            vargs[t].tid = t;
            vargs[t].use_f32 = use_f32;
            vargs[t].v_in = v0;
            vargs[t].v_out = v1;
            pthread_create(&tids[t], NULL, vi_otf_worker, &vargs[t]);
        }
        vi_lo = 1e100; vi_hi = -1e100;
        for (int t = 0; t < threads; t++) {
            pthread_join(tids[t], NULL);
            if (vargs[t].lo_diff < vi_lo) vi_lo = vargs[t].lo_diff;
            if (vargs[t].hi_diff > vi_hi) vi_hi = vargs[t].hi_diff;
        }
        double base = load_v(v1, s_empty_gid, use_f32);
        if (use_f32) {
            float *p = (float *)v1;
            float fb = (float)base;
            for (uint64_t u = 0; u < N_full; u++) p[u] -= fb;
        } else {
            double *p = (double *)v1;
            for (uint64_t u = 0; u < N_full; u++) p[u] -= base;
        }
        void *tmp = v0; v0 = v1; v1 = tmp;
        vi_iters = it + 1;
        if (verbose && (vi_iters % 50 == 0)) {
            fprintf(stderr, "  VI it=%d 2*lo=%.8f 2*hi=%.8f span=%.2e (%.1fs)\n",
                    vi_iters, 2.0 * vi_lo, 2.0 * vi_hi, 2.0 * (vi_hi - vi_lo), now_sec() - t_start);
        }
        if (2.0 * (vi_hi - vi_lo) < vi_tol) break;
    }
    free(v1); v1 = NULL;
    free(vargs);

    uint64_t N_closed = N_full;
    uint8_t *pi = NULL;
    double pe_lo = vi_lo, pe_hi = vi_hi;
    int pe_iters = vi_iters;

    if (mode != MODE_STRICT_LEX) {
        /* Extract greedy policy */
        pi = (uint8_t *)malloc((size_t)N_full);
        if (!pi) die("OOM pi");
        PolExtractArg pea = { v0, use_f32, pi };
        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < threads; t++) pthread_create(&tids[t], NULL, pol_extract_worker, &pea);
        for (int t = 0; t < threads; t++) pthread_join(tids[t], NULL);

        /* Extract minimal pi-closed subset reachable from s_empty_gid */
        uint64_t *vis = (uint64_t *)calloc((size_t)((N_full + 63ULL) / 64ULL), sizeof(uint64_t));
        uint64_t qcap = (N_full < 1048576ULL) ? N_full : 1048576ULL;
        uint64_t *queue = (uint64_t *)malloc((size_t)qcap * sizeof(uint64_t));
        if (!vis || !queue) die("OOM closure BFS");

        uint64_t qh = 0, qt = 0;
        vis[s_empty_gid >> 6] |= (1ULL << (s_empty_gid & 63ULL));
        queue[qt++] = s_empty_gid;
        while (qh < qt) {
            uint64_t u = queue[qh++];
            /* Find shard/local index of u via binary search on shard_offset or direct lookup */
            int lo_sh = 0, hi_sh = N_SHARDS - 1;
            while (lo_sh < hi_sh) {
                int mid = (lo_sh + hi_sh + 1) >> 1;
                if (shard_offset[mid] <= u) lo_sh = mid;
                else hi_sh = mid - 1;
            }
            uint64_t key = shards[lo_sh].keys[u - shard_offset[lo_sh]];
            int R[MAX_W + 1], C[MAX_W + 1];
            uint32_t xb, yb;
            unpack_key(key, &g_cfg, R, C, &xb, &yb);
            int act = (int)pi[u];
            for (uint32_t b = 0; b < 2U; b++) {
                int dummy = 0;
                uint64_t nk = step_dir(R, C, xb, yb, act, b, &g_cfg, &dummy);
                uint64_t nxt = global_lookup(nk);
                if (!((vis[nxt >> 6] >> (nxt & 63ULL)) & 1ULL)) {
                    vis[nxt >> 6] |= (1ULL << (nxt & 63ULL));
                    if (qt >= qcap) {
                        uint64_t nq = qcap + qcap / 2ULL;
                        if (nq > N_full) nq = N_full;
                        queue = (uint64_t *)realloc(queue, (size_t)nq * sizeof(uint64_t));
                        if (!queue) die("OOM queue grow");
                        qcap = nq;
                    }
                    queue[qt++] = nxt;
                }
            }
        }
        free(queue);
        N_closed = qt;

        /* Compact shards, pi, and v0 in-place left-to-right! */
        uint64_t dst_global = 0;
        uint64_t new_offset[N_SHARDS + 1];
        new_offset[0] = 0;
        for (int sh = 0; sh < N_SHARDS; sh++) {
            Shard *s = &shards[sh];
            free(s->ht); s->ht = NULL;
            uint64_t off = shard_offset[sh];
            uint32_t wc = 0;
            for (uint32_t i = 0; i < s->count; i++) {
                uint64_t gid = off + (uint64_t)i;
                if ((vis[gid >> 6] >> (gid & 63ULL)) & 1ULL) {
                    s->keys[wc++] = s->keys[i];
                    pi[dst_global] = pi[gid];
                    if (use_f32) ((float *)v0)[dst_global] = ((float *)v0)[gid];
                    else ((double *)v0)[dst_global] = ((double *)v0)[gid];
                    dst_global++;
                }
            }
            s->count = wc;
            s->cap = wc ? wc : 1U;
            s->keys = (uint64_t *)realloc(s->keys, (size_t)s->cap * sizeof(uint64_t));
            new_offset[sh + 1] = dst_global;

            uint32_t nht = 64U;
            while ((uint64_t)nht * 65ULL < (uint64_t)wc * 100ULL) nht <<= 1;
            shard_rehash(s, nht);
        }
        assert(dst_global == N_closed);
        memcpy(shard_offset, new_offset, sizeof(new_offset));
        free(vis);

        pi = (uint8_t *)realloc(pi, (size_t)N_closed);
        v0 = realloc(v0, (size_t)N_closed * vsize);
        s_empty_gid = global_lookup(s_empty_key);

        if (verbose) {
            fprintf(stderr, "  Closure compaction done: N_closed=%llu (%.2f%%, RSS=%.1f MB)\n",
                    (unsigned long long)N_closed, 100.0 * (double)N_closed / (double)N_full, peak_rss_mb());
        }

        /* Refine fixed-policy evaluation on N_closed */
        void *cv1 = malloc((size_t)N_closed * vsize);
        if (!cv1) die("OOM cv1");
        PEArg *pargs = (PEArg *)calloc((size_t)threads, sizeof(PEArg));
        double pe_tol = use_f32 ? 5e-6 : 1e-10;
        for (int it = 0; it < 300; it++) {
            atomic_store(&g_work_sh, 0U);
            for (int t = 0; t < threads; t++) {
                pargs[t].use_f32 = use_f32;
                pargs[t].pi = pi;
                pargs[t].v_in = v0;
                pargs[t].v_out = cv1;
                pthread_create(&tids[t], NULL, pe_otf_worker, &pargs[t]);
            }
            pe_lo = 1e100; pe_hi = -1e100;
            for (int t = 0; t < threads; t++) {
                pthread_join(tids[t], NULL);
                if (pargs[t].lo_diff < pe_lo) pe_lo = pargs[t].lo_diff;
                if (pargs[t].hi_diff > pe_hi) pe_hi = pargs[t].hi_diff;
            }
            double base = load_v(cv1, s_empty_gid, use_f32);
            if (use_f32) {
                float *p = (float *)cv1;
                float fb = (float)base;
                for (uint64_t u = 0; u < N_closed; u++) p[u] -= fb;
            } else {
                double *p = (double *)cv1;
                for (uint64_t u = 0; u < N_closed; u++) p[u] -= base;
            }
            void *tmp = v0; v0 = cv1; cv1 = tmp;
            pe_iters = it + 1;
            if (2.0 * (pe_hi - pe_lo) < pe_tol) break;
        }
        free(cv1);
        free(pargs);
    }

    /* Quantize potentials into int32_t (free v0 right after quantizing to save RAM) */
    double min_v = 1e100;
    for (uint64_t u = 0; u < N_closed; u++) {
        double val = load_v(v0, u, use_f32);
        if (val < min_v) min_v = val;
    }
    int32_t *v_int = (int32_t *)malloc((size_t)N_closed * sizeof(int32_t));
    if (!v_int) die("OOM v_int");
    for (uint64_t u = 0; u < N_closed; u++) {
        int64_t q = llround((load_v(v0, u, use_f32) - min_v) * (double)S);
        assert(q >= INT32_MIN && q <= INT32_MAX);
        v_int[u] = (int32_t)q;
    }
    free(v0); v0 = NULL;

    /* Integer damped Jacobi refinement + exact __int128 gap evaluation */
    int32_t *v_tmp = (int32_t *)malloc((size_t)N_closed * sizeof(int32_t));
    if (!v_tmp) die("OOM v_tmp");
    IntCheckArg *iargs = (IntCheckArg *)calloc((size_t)threads, sizeof(IntCheckArg));

    int64_t min_lhs = 0, max_lhs = 0;
    for (int pass = 0; pass <= 25; pass++) {
        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < threads; t++) {
            iargs[t].S = S;
            iargs[t].pi = pi;
            iargs[t].v_in = v_int;
            pthread_create(&tids[t], NULL, int_gap_worker, &iargs[t]);
        }
        min_lhs = INT64_MAX; max_lhs = INT64_MIN;
        for (int t = 0; t < threads; t++) {
            pthread_join(tids[t], NULL);
            if (iargs[t].min_lhs < min_lhs) min_lhs = iargs[t].min_lhs;
            if (iargs[t].max_lhs > max_lhs) max_lhs = iargs[t].max_lhs;
        }
        if (pass == 0 && verbose) {
            fprintf(stderr, "  Int pass 0: [min_lhs, max_lhs] = [%lld, %lld] (spread=%lld)\n",
                    (long long)min_lhs, (long long)max_lhs, (long long)(max_lhs - min_lhs));
        }
        if (max_lhs - min_lhs <= 2 || pass == 25) break;

        int64_t g_est = (min_lhs + max_lhs) / 2;
        atomic_store(&g_work_sh, 0U);
        for (int t = 0; t < threads; t++) {
            iargs[t].S = S;
            iargs[t].g_est = g_est;
            iargs[t].pi = pi;
            iargs[t].v_in = v_int;
            iargs[t].v_out = v_tmp;
            pthread_create(&tids[t], NULL, int_damped_jacobi_worker, &iargs[t]);
        }
        for (int t = 0; t < threads; t++) pthread_join(tids[t], NULL);
        int32_t anchor = v_tmp[s_empty_gid];
        for (uint64_t u = 0; u < N_closed; u++) v_tmp[u] -= anchor;
        int32_t *swp = v_int; v_int = v_tmp; v_tmp = swp;
    }

    int32_t v_min_i = INT32_MAX, v_max_i = INT32_MIN;
    for (uint64_t u = 0; u < N_closed; u++) {
        if (v_int[u] < v_min_i) v_min_i = v_int[u];
        if (v_int[u] > v_max_i) v_max_i = v_int[u];
    }
    for (uint64_t u = 0; u < N_closed; u++) v_int[u] -= v_min_i;

    /* Final strict __int128 verification */
    atomic_store(&g_work_sh, 0U);
    for (int t = 0; t < threads; t++) {
        iargs[t].S = S;
        iargs[t].pi = pi;
        iargs[t].v_in = v_int;
        pthread_create(&tids[t], NULL, int_gap_worker, &iargs[t]);
    }
    min_lhs = INT64_MAX; max_lhs = INT64_MIN;
    for (int t = 0; t < threads; t++) {
        pthread_join(tids[t], NULL);
        if (iargs[t].min_lhs < min_lhs) min_lhs = iargs[t].min_lhs;
        if (iargs[t].max_lhs > max_lhs) max_lhs = iargs[t].max_lhs;
    }
    int64_t gap = max_lhs;
    assert(gap > 0);

    uint64_t g_red = gcd_u64((uint64_t)gap, (uint64_t)S);
    double t_tot = now_sec() - t_start;
    printf("RESULT w=%d mode=%d f32=%d N_full=%llu N_closed=%llu (%.2f%%) ",
           w, mode, use_f32, (unsigned long long)N_full, (unsigned long long)N_closed,
           100.0 * (double)N_closed / (double)N_full);
    printf("vi_it=%d 2*vi_hi=%.8f pe_it=%d 2*pe_hi=%.9f S=%lld gap=%lld spread=%lld rat=%llu/%llu UB_9dp=",
           vi_iters, 2.0 * vi_hi, pe_iters, 2.0 * pe_hi, (long long)S, (long long)gap,
           (long long)(max_lhs - min_lhs),
           (unsigned long long)((uint64_t)gap / g_red),
           (unsigned long long)((uint64_t)S / g_red));
    print_ceil_dec(gap, S, 9);
    printf(" v_span=[0,%lld] time=%.2fs peak_rss=%.1fMB\n",
           (long long)((int64_t)v_max_i - (int64_t)v_min_i), t_tot, peak_rss_mb());

    if (out_path) {
        FILE *fp = fopen(out_path, "wb");
        if (!fp) die("Cannot open output file");
        U64Header hdr;
        hdr.magic = CERT_U64_MAGIC;
        hdr.w = w;
        hdr.mode = mode;
        hdr.N_closed = N_closed;
        hdr.S = S;
        hdr.gap = gap;
        hdr.flags = (mode == MODE_STRICT_LEX) ? 0ULL : 1ULL;
        if (fwrite(&hdr, sizeof(hdr), 1, fp) != 1) die("Write hdr fail");
        for (int sh = 0; sh < N_SHARDS; sh++) {
            if (shards[sh].count &&
                fwrite(shards[sh].keys, sizeof(uint64_t), shards[sh].count, fp) != shards[sh].count) {
                die("Write keys fail");
            }
        }
        if (hdr.flags & 1ULL) {
            if (fwrite(pi, 1, (size_t)N_closed, fp) != (size_t)N_closed) die("Write pi fail");
        }
        if (fwrite(v_int, sizeof(int32_t), (size_t)N_closed, fp) != (size_t)N_closed) die("Write v fail");
        fclose(fp);
        if (verbose) fprintf(stderr, "Wrote certificate to %s\n", out_path);
    }

    free(v_int); free(v_tmp); free(iargs); free(tids);
    if (pi) free(pi);
    for (int sh = 0; sh < N_SHARDS; sh++) {
        free(shards[sh].keys);
        free(shards[sh].ht);
    }
    return 0;
}
