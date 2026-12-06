#include <assert.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

#define MAX_W 9
#define INF_VAL 99
#define ENC_OFFSET 20
#define ENC_INF 63
#define CERT_MAGIC 0x4339314652543031ULL /* "C91FRT01" */

typedef struct {
    uint64_t lo;
    uint64_t hi;
} Key128;

typedef struct {
    uint64_t magic;
    int32_t w;
    int32_t Cmax;
    int32_t K_bal;
    uint32_t N_closed;
    int64_t S;
    int64_t gap;
} CertHeader;

typedef struct {
    int w;
    int Cmax;
    int K_bal;
    uint32_t mask_bits;
} ModelCfg;

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint64_t hash_key(Key128 k) {
    uint64_t h1 = splitmix64(k.lo);
    uint64_t h2 = splitmix64(k.hi ^ 0x517cc1b727220a95ULL);
    return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
}

static inline int key_eq(Key128 a, Key128 b) {
    return a.lo == b.lo && a.hi == b.hi;
}

static inline int key_lt(Key128 a, Key128 b) {
    return (a.lo < b.lo) || (a.lo == b.lo && a.hi < b.hi);
}

static inline uint64_t pack_side(const int *arr, uint32_t bits, int w) {
    uint64_t res = 0;
    for (int k = 1; k <= w; k++) {
        int val = arr[k];
        uint64_t enc;
        if (val == INF_VAL) {
            enc = ENC_INF;
        } else {
            assert(val >= -ENC_OFFSET && val <= (62 - ENC_OFFSET));
            enc = (uint64_t)(val + ENC_OFFSET);
        }
        res = (res << 6) | enc;
    }
    res = (res << w) | (uint64_t)bits;
    return res;
}

static inline void unpack_side(uint64_t word, int w, uint32_t mask, int *arr, uint32_t *bits_out) {
    *bits_out = (uint32_t)(word & mask);
    uint64_t t = word >> w;
    for (int k = w; k >= 1; k--) {
        uint64_t enc = t & 63ULL;
        t >>= 6;
        arr[k] = (enc == ENC_INF) ? INF_VAL : ((int)enc - ENC_OFFSET);
    }
    arr[0] = 0;
}

static inline Key128 canonicalize(const int *R, const int *C, uint32_t xb, uint32_t yb, const ModelCfg *cfg) {
    uint64_t r0 = pack_side(R, xb, cfg->w);
    uint64_t c0 = pack_side(C, yb, cfg->w);
    uint64_t r1 = pack_side(R, xb ^ cfg->mask_bits, cfg->w);
    uint64_t c1 = pack_side(C, yb ^ cfg->mask_bits, cfg->w);

    Key128 k0 = { r0, c0 };
    Key128 k1 = { r1, c1 };
    Key128 k2 = { c0, r0 };
    Key128 k3 = { c1, r1 };

    Key128 best = k0;
    if (key_lt(k1, best)) best = k1;
    if (key_lt(k2, best)) best = k2;
    if (key_lt(k3, best)) best = k3;
    return best;
}

static inline Key128 step_X(const int *R_old, const int *C_old, uint32_t xb, uint32_t yb,
                            uint32_t x, const ModelCfg *cfg, int *cost_out) {
    const int w = cfg->w;
    int nR[MAX_W + 1];
    nR[w] = (R_old[w] == INF_VAL) ? INF_VAL : (R_old[w] + 1);
    for (int k = w - 1; k >= 0; k--) {
        uint32_t yk = (yb >> k) & 1U;
        int sub = (x == yk) ? 0 : 1;
        int v = (R_old[k] == INF_VAL) ? INF_VAL : (R_old[k] + 1);
        if (nR[k + 1] != INF_VAL && nR[k + 1] + 1 < v) {
            v = nR[k + 1] + 1;
        }
        if (R_old[k + 1] != INF_VAL && R_old[k + 1] + sub < v) {
            v = R_old[k + 1] + sub;
        }
        nR[k] = v;
    }
    int d0 = nR[0];
    assert(d0 != INF_VAL);
    *cost_out = d0;

    int R_new[MAX_W + 1];
    int C_new[MAX_W + 1];
    R_new[0] = 0;
    C_new[0] = 0;
    for (int k = 1; k <= w; k++) {
        R_new[k] = (nR[k] == INF_VAL) ? INF_VAL : (nR[k] - d0);
    }
    C_new[1] = -d0;
    for (int k = 2; k <= w; k++) {
        C_new[k] = (C_old[k - 1] == INF_VAL) ? INF_VAL : (C_old[k - 1] - d0);
    }

    if (cfg->Cmax < INF_VAL) {
        int mn = 0;
        for (int k = 1; k <= w; k++) {
            if (R_new[k] != INF_VAL && R_new[k] < mn) mn = R_new[k];
            if (C_new[k] != INF_VAL && C_new[k] < mn) mn = C_new[k];
        }
        for (int k = 1; k <= w; k++) {
            if (R_new[k] != INF_VAL && R_new[k] - mn > cfg->Cmax) R_new[k] = INF_VAL;
            if (C_new[k] != INF_VAL && C_new[k] - mn > cfg->Cmax) C_new[k] = INF_VAL;
        }
    }

    uint32_t nxb = ((xb << 1) | x) & cfg->mask_bits;
    return canonicalize(R_new, C_new, nxb, yb, cfg);
}

static inline void allowed_actions(const int *R, const int *C, const ModelCfg *cfg,
                                   int *allow_x, int *allow_y) {
    if (cfg->K_bal < 0) {
        *allow_x = 1;
        *allow_y = 1;
        return;
    }
    int minR = INF_VAL;
    int minC = INF_VAL;
    for (int k = 1; k <= cfg->w; k++) {
        if (R[k] < minR) minR = R[k];
        if (C[k] < minC) minC = C[k];
    }
    if (minR == INF_VAL && minC == INF_VAL) {
        *allow_x = 1;
        *allow_y = 1;
    } else if (minR == INF_VAL) {
        *allow_x = 0;
        *allow_y = 1;
    } else if (minC == INF_VAL) {
        *allow_x = 1;
        *allow_y = 0;
    } else {
        *allow_x = (minR <= minC + cfg->K_bal) ? 1 : 0;
        *allow_y = (minC <= minR + cfg->K_bal) ? 1 : 0;
        if (!*allow_x && !*allow_y) {
            if (minR <= minC) *allow_x = 1;
            else *allow_y = 1;
        }
    }
}

/* State storage and open-addressed hash table */
typedef struct {
    Key128 *keys;
    uint32_t *next;   /* 4 * N: [X0, X1, Y0, Y1] */
    int8_t *costs;    /* 4 * N: [cX0, cX1, cY0, cY1] */
    uint8_t *avail;   /* N: bit0=X, bit1=Y */
    uint32_t count;
    uint32_t cap_states;
    uint64_t max_states_limit;

    uint32_t *ht;
    uint64_t ht_cap;  /* power of 2 */
} Graph;

static void die(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(1);
}

static void graph_grow_ht(Graph *g, uint64_t new_cap) {
    uint32_t *nht = (uint32_t *)malloc((size_t)new_cap * sizeof(uint32_t));
    if (!nht) die("OOM allocating hash table");
    memset(nht, 0xFF, (size_t)new_cap * sizeof(uint32_t));
    uint64_t mask = new_cap - 1;
    for (uint32_t i = 0; i < g->count; i++) {
        uint64_t h = hash_key(g->keys[i]) & mask;
        while (nht[h] != UINT32_MAX) {
            h = (h + 1) & mask;
        }
        nht[h] = i;
    }
    free(g->ht);
    g->ht = nht;
    g->ht_cap = new_cap;
}

static void graph_grow_states(Graph *g) {
    uint64_t ncap = (uint64_t)g->cap_states * 2ULL;
    if (ncap > g->max_states_limit) ncap = g->max_states_limit;
    if (ncap <= g->cap_states) die("Exceeded max_states_limit (-M)");
    Key128 *nkeys = (Key128 *)realloc(g->keys, (size_t)ncap * sizeof(Key128));
    uint32_t *nnext = (uint32_t *)realloc(g->next, (size_t)ncap * 4ULL * sizeof(uint32_t));
    int8_t *ncosts = (int8_t *)realloc(g->costs, (size_t)ncap * 4ULL * sizeof(int8_t));
    uint8_t *navail = (uint8_t *)realloc(g->avail, (size_t)ncap * sizeof(uint8_t));
    if (!nkeys || !nnext || !ncosts || !navail) die("OOM growing state arrays");
    g->keys = nkeys;
    g->next = nnext;
    g->costs = ncosts;
    g->avail = navail;
    g->cap_states = (uint32_t)ncap;
}

static uint32_t graph_get_or_insert(Graph *g, Key128 key) {
    if ((uint64_t)g->count * 10ULL >= g->ht_cap * 6ULL) {
        graph_grow_ht(g, g->ht_cap * 2ULL);
    }
    uint64_t mask = g->ht_cap - 1;
    uint64_t h = hash_key(key) & mask;
    while (g->ht[h] != UINT32_MAX) {
        uint32_t id = g->ht[h];
        if (key_eq(g->keys[id], key)) return id;
        h = (h + 1) & mask;
    }
    if (g->count >= g->cap_states) {
        graph_grow_states(g);
    }
    uint32_t id = g->count++;
    g->keys[id] = key;
    g->avail[id] = 0;
    g->ht[h] = id;
    return id;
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

static void build_mdp_bfs(Graph *g, const ModelCfg *cfg, uint64_t init_cap, uint64_t max_lim, int verbose) {
    g->count = 0;
    g->cap_states = (uint32_t)init_cap;
    g->max_states_limit = max_lim;
    g->keys = (Key128 *)malloc((size_t)init_cap * sizeof(Key128));
    g->next = (uint32_t *)malloc((size_t)init_cap * 4ULL * sizeof(uint32_t));
    g->costs = (int8_t *)malloc((size_t)init_cap * 4ULL * sizeof(int8_t));
    g->avail = (uint8_t *)malloc((size_t)init_cap * sizeof(uint8_t));
    g->ht_cap = 1024;
    while (g->ht_cap < init_cap * 2ULL) g->ht_cap <<= 1;
    g->ht = (uint32_t *)malloc((size_t)g->ht_cap * sizeof(uint32_t));
    if (!g->keys || !g->next || !g->costs || !g->avail || !g->ht) die("OOM init graph");
    memset(g->ht, 0xFF, (size_t)g->ht_cap * sizeof(uint32_t));

    int R0[MAX_W + 1], C0[MAX_W + 1];
    R0[0] = 0; C0[0] = 0;
    for (int k = 1; k <= cfg->w; k++) {
        R0[k] = INF_VAL;
        C0[k] = INF_VAL;
    }
    Key128 init_key = canonicalize(R0, C0, 0, 0, cfg);
    uint32_t s_init = graph_get_or_insert(g, init_key);
    assert(s_init == 0);

    double t0 = now_sec();
    uint32_t q = 0;
    while (q < g->count) {
        Key128 cur = g->keys[q];
        int R[MAX_W + 1], C[MAX_W + 1];
        uint32_t xb, yb;
        unpack_side(cur.lo, cfg->w, cfg->mask_bits, R, &xb);
        unpack_side(cur.hi, cfg->w, cfg->mask_bits, C, &yb);

        int ax = 0, ay = 0;
        allowed_actions(R, C, cfg, &ax, &ay);
        uint8_t av = (uint8_t)((ax ? 1 : 0) | (ay ? 2 : 0));
        g->avail[q] = av;

        uint64_t base = (uint64_t)q * 4ULL;
        if (ax) {
            for (uint32_t b = 0; b < 2; b++) {
                int c = 0;
                Key128 nk = step_X(R, C, xb, yb, b, cfg, &c);
                uint32_t nid = graph_get_or_insert(g, nk);
                g->next[base + b] = nid;
                g->costs[base + b] = (int8_t)c;
            }
        } else {
            g->next[base + 0] = UINT32_MAX;
            g->next[base + 1] = UINT32_MAX;
            g->costs[base + 0] = 0;
            g->costs[base + 1] = 0;
        }
        if (ay) {
            for (uint32_t b = 0; b < 2; b++) {
                int c = 0;
                Key128 nk = step_X(C, R, yb, xb, b, cfg, &c);
                uint32_t nid = graph_get_or_insert(g, nk);
                g->next[base + 2 + b] = nid;
                g->costs[base + 2 + b] = (int8_t)c;
            }
        } else {
            g->next[base + 2] = UINT32_MAX;
            g->next[base + 3] = UINT32_MAX;
            g->costs[base + 2] = 0;
            g->costs[base + 3] = 0;
        }

        q++;
        if (verbose && (q % 5000000U == 0)) {
            fprintf(stderr, "  BFS processed=%u discovered=%u (%.1fs, RSS=%.1f MB)\n",
                    q, g->count, now_sec() - t0, peak_rss_mb());
        }
    }
    free(g->ht);
    g->ht = NULL;
    g->ht_cap = 0;
}

/* Multi-threaded Value Iteration */
typedef struct {
    const Graph *g;
    const double *v_in;
    double *v_out;
    uint32_t lo_idx;
    uint32_t hi_idx;
    double local_min_diff;
    double local_max_diff;
} VIWorkerArgs;

static void *vi_worker(void *arg) {
    VIWorkerArgs *wa = (VIWorkerArgs *)arg;
    const Graph *g = wa->g;
    const double *v_in = wa->v_in;
    double *v_out = wa->v_out;
    const uint32_t *next = g->next;
    const int8_t *costs = g->costs;
    const uint8_t *avail = g->avail;
    double mn = 1e100, mx = -1e100;

    for (uint32_t u = wa->lo_idx; u < wa->hi_idx; u++) {
        uint64_t base = (uint64_t)u * 4ULL;
        uint8_t av = avail[u];
        double best = 1e100;
        if (av & 1U) {
            double vx = 0.5 * ((double)costs[base + 0] + v_in[next[base + 0]]
                             + (double)costs[base + 1] + v_in[next[base + 1]]);
            best = vx;
        }
        if (av & 2U) {
            double vy = 0.5 * ((double)costs[base + 2] + v_in[next[base + 2]]
                             + (double)costs[base + 3] + v_in[next[base + 3]]);
            if (vy < best) best = vy;
        }
        v_out[u] = best;
        double d = best - v_in[u];
        if (d < mn) mn = d;
        if (d > mx) mx = d;
    }
    wa->local_min_diff = mn;
    wa->local_max_diff = mx;
    return NULL;
}

/* Multi-threaded Closed Policy Evaluation */
typedef struct {
    uint32_t n_closed;
    const uint32_t *c_n0;
    const uint32_t *c_n1;
    const int8_t *c_costsum;
    const double *v_in;
    double *v_out;
    uint32_t lo_idx;
    uint32_t hi_idx;
    double local_min_diff;
    double local_max_diff;
} PolEvalArgs;

static void *poleval_worker(void *arg) {
    PolEvalArgs *pa = (PolEvalArgs *)arg;
    const double *v_in = pa->v_in;
    double *v_out = pa->v_out;
    double mn = 1e100, mx = -1e100;
    for (uint32_t i = pa->lo_idx; i < pa->hi_idx; i++) {
        double vn = 0.5 * ((double)pa->c_costsum[i] + v_in[pa->c_n0[i]] + v_in[pa->c_n1[i]]);
        v_out[i] = vn;
        double d = vn - v_in[i];
        if (d < mn) mn = d;
        if (d > mx) mx = d;
    }
    pa->local_min_diff = mn;
    pa->local_max_diff = mx;
    return NULL;
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static void print_ub_decimal(int64_t gap, int64_t S, int digits) {
    if (gap <= 0) {
        printf("<= 0.0\n");
        return;
    }
    __int128 scale = 1;
    for (int i = 0; i < digits; i++) scale *= 10;
    __int128 num = (__int128)gap * scale;
    __int128 q = (num + S - 1) / S; /* ceiling! */
    __int128 int_part = q / scale;
    __int128 frac_part = q % scale;
    printf("%lld.%0*lld", (long long)int_part, digits, (long long)frac_part);
}

int main(int argc, char **argv) {
    int w = 4;
    int Cmax = INF_VAL;
    int K_bal = -1;
    int threads = 16;
    int max_iters = 400;
    int64_t S = 100000000LL; /* 10^8 */
    uint64_t max_lim = 350000000ULL;
    const char *out_path = NULL;
    int verbose = 1;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-w") == 0 && i + 1 < argc) w = atoi(argv[++i]);
        else if (strcmp(argv[i], "-c") == 0 && i + 1 < argc) Cmax = atoi(argv[++i]);
        else if (strcmp(argv[i], "-b") == 0 && i + 1 < argc) K_bal = atoi(argv[++i]);
        else if (strcmp(argv[i], "-t") == 0 && i + 1 < argc) threads = atoi(argv[++i]);
        else if (strcmp(argv[i], "-i") == 0 && i + 1 < argc) max_iters = atoi(argv[++i]);
        else if (strcmp(argv[i], "-S") == 0 && i + 1 < argc) S = atoll(argv[++i]);
        else if (strcmp(argv[i], "-M") == 0 && i + 1 < argc) max_lim = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) out_path = argv[++i];
        else if (strcmp(argv[i], "-q") == 0) verbose = 0;
        else {
            fprintf(stderr, "Usage: %s [-w width] [-c Cmax] [-b K_bal] [-t threads] [-i iters] [-S scale] [-M max_states] [-o cert.bin] [-q]\n", argv[0]);
            return 1;
        }
    }

    if (w < 2 || w > MAX_W) die("w must be in [2, 9]");
    if (threads < 1) threads = 1;
    if (threads > 64) threads = 64;

    ModelCfg cfg;
    cfg.w = w;
    cfg.Cmax = Cmax;
    cfg.K_bal = K_bal;
    cfg.mask_bits = (1U << w) - 1U;

    uint64_t init_cap = 65536;
    if (w >= 6) init_cap = 2097152;
    if (w >= 7) init_cap = 16777216;
    if (init_cap > max_lim) init_cap = max_lim;

    double t_start = now_sec();
    Graph g;
    build_mdp_bfs(&g, &cfg, init_cap, max_lim, verbose);
    double t_bfs = now_sec() - t_start;
    uint32_t N = g.count;
    if (verbose) {
        fprintf(stderr, "[w=%d Cmax=%d K_bal=%d] BFS done: N_full=%u in %.2fs (RSS=%.1f MB)\n",
                w, Cmax, K_bal, N, t_bfs, peak_rss_mb());
    }

    /* Parallel Value Iteration on full MDP */
    double *v0 = (double *)calloc(N, sizeof(double));
    double *v1 = (double *)malloc((size_t)N * sizeof(double));
    if (!v0 || !v1) die("OOM VI vectors");

    double vi_lo = 0.0, vi_hi = 0.0;
    int vi_iters = 0;
    int use_threads = (N < 50000U) ? 1 : threads;
    VIWorkerArgs *wargs = (VIWorkerArgs *)calloc((size_t)use_threads, sizeof(VIWorkerArgs));
    pthread_t *tids = (pthread_t *)calloc((size_t)use_threads, sizeof(pthread_t));

    for (int it = 0; it < max_iters; it++) {
        uint32_t chunk = (N + (uint32_t)use_threads - 1U) / (uint32_t)use_threads;
        for (int t = 0; t < use_threads; t++) {
            uint32_t lo = (uint32_t)t * chunk;
            uint32_t hi = lo + chunk;
            if (lo > N) lo = N;
            if (hi > N) hi = N;
            wargs[t].g = &g;
            wargs[t].v_in = v0;
            wargs[t].v_out = v1;
            wargs[t].lo_idx = lo;
            wargs[t].hi_idx = hi;
            if (use_threads == 1) {
                vi_worker(&wargs[0]);
            } else {
                pthread_create(&tids[t], NULL, vi_worker, &wargs[t]);
            }
        }
        vi_lo = 1e100;
        vi_hi = -1e100;
        for (int t = 0; t < use_threads; t++) {
            if (use_threads > 1) pthread_join(tids[t], NULL);
            if (wargs[t].local_min_diff < vi_lo) vi_lo = wargs[t].local_min_diff;
            if (wargs[t].local_max_diff > vi_hi) vi_hi = wargs[t].local_max_diff;
        }
        double base = v1[0];
        for (uint32_t u = 0; u < N; u++) v1[u] -= base;
        double *tmp = v0; v0 = v1; v1 = tmp;
        vi_iters = it + 1;
        if (2.0 * (vi_hi - vi_lo) < 1e-8) break;
    }

    /* Extract greedy policy pi[u] in {0=X, 1=Y} */
    uint8_t *pi_full = (uint8_t *)malloc(N);
    if (!pi_full) die("OOM pi_full");
    for (uint32_t u = 0; u < N; u++) {
        uint8_t av = g.avail[u];
        if (av == 1U) {
            pi_full[u] = 0;
        } else if (av == 2U) {
            pi_full[u] = 1;
        } else {
            uint64_t base = (uint64_t)u * 4ULL;
            double vx = 0.5 * ((double)g.costs[base + 0] + v0[g.next[base + 0]]
                             + (double)g.costs[base + 1] + v0[g.next[base + 1]]);
            double vy = 0.5 * ((double)g.costs[base + 2] + v0[g.next[base + 2]]
                             + (double)g.costs[base + 3] + v0[g.next[base + 3]]);
            pi_full[u] = (vy < vx) ? 1U : 0U;
        }
    }

    /* BFS from state 0 under fixed policy pi_full to extract minimal closed subset C */
    uint32_t *full_to_closed = (uint32_t *)malloc((size_t)N * sizeof(uint32_t));
    uint32_t *closed_to_full = (uint32_t *)malloc((size_t)N * sizeof(uint32_t));
    if (!full_to_closed || !closed_to_full) die("OOM closure map");
    memset(full_to_closed, 0xFF, (size_t)N * sizeof(uint32_t));

    uint32_t n_closed = 0;
    full_to_closed[0] = 0;
    closed_to_full[n_closed++] = 0;
    for (uint32_t qi = 0; qi < n_closed; qi++) {
        uint32_t u = closed_to_full[qi];
        uint64_t base = (uint64_t)u * 4ULL + (uint64_t)pi_full[u] * 2ULL;
        for (int b = 0; b < 2; b++) {
            uint32_t v_id = g.next[base + (uint64_t)b];
            assert(v_id != UINT32_MAX);
            if (full_to_closed[v_id] == UINT32_MAX) {
                full_to_closed[v_id] = n_closed;
                closed_to_full[n_closed++] = v_id;
            }
        }
    }

    /* Compact closed subgraph for refined fixed-policy evaluation */
    Key128 *c_keys = (Key128 *)malloc((size_t)n_closed * sizeof(Key128));
    uint8_t *c_pi = (uint8_t *)malloc(n_closed);
    uint32_t *c_n0 = (uint32_t *)malloc((size_t)n_closed * sizeof(uint32_t));
    uint32_t *c_n1 = (uint32_t *)malloc((size_t)n_closed * sizeof(uint32_t));
    int8_t *c_costsum = (int8_t *)malloc(n_closed);
    double *cv0 = (double *)malloc((size_t)n_closed * sizeof(double));
    double *cv1 = (double *)malloc((size_t)n_closed * sizeof(double));
    if (!c_keys || !c_pi || !c_n0 || !c_n1 || !c_costsum || !cv0 || !cv1) die("OOM closed arrays");

    for (uint32_t i = 0; i < n_closed; i++) {
        uint32_t u = closed_to_full[i];
        c_keys[i] = g.keys[u];
        c_pi[i] = pi_full[u];
        cv0[i] = v0[u];
        uint64_t base = (uint64_t)u * 4ULL + (uint64_t)pi_full[u] * 2ULL;
        c_n0[i] = full_to_closed[g.next[base + 0]];
        c_n1[i] = full_to_closed[g.next[base + 1]];
        c_costsum[i] = (int8_t)(g.costs[base + 0] + g.costs[base + 1]);
        assert(c_n0[i] < n_closed && c_n1[i] < n_closed);
    }

    /* Free full MDP buffers before dense policy refinement */
    free(g.keys); free(g.next); free(g.costs); free(g.avail);
    free(v0); free(v1); free(pi_full);
    free(full_to_closed); free(closed_to_full);

    int c_threads = (n_closed < 50000U) ? 1 : threads;
    PolEvalArgs *pargs = (PolEvalArgs *)calloc((size_t)c_threads, sizeof(PolEvalArgs));
    double p_lo = 0.0, p_hi = 0.0;
    int p_iters = 0;
    for (int it = 0; it < 600; it++) {
        uint32_t chunk = (n_closed + (uint32_t)c_threads - 1U) / (uint32_t)c_threads;
        for (int t = 0; t < c_threads; t++) {
            uint32_t lo = (uint32_t)t * chunk;
            uint32_t hi = lo + chunk;
            if (lo > n_closed) lo = n_closed;
            if (hi > n_closed) hi = n_closed;
            pargs[t].n_closed = n_closed;
            pargs[t].c_n0 = c_n0;
            pargs[t].c_n1 = c_n1;
            pargs[t].c_costsum = c_costsum;
            pargs[t].v_in = cv0;
            pargs[t].v_out = cv1;
            pargs[t].lo_idx = lo;
            pargs[t].hi_idx = hi;
            if (c_threads == 1) poleval_worker(&pargs[0]);
            else pthread_create(&tids[t], NULL, poleval_worker, &pargs[t]);
        }
        p_lo = 1e100; p_hi = -1e100;
        for (int t = 0; t < c_threads; t++) {
            if (c_threads > 1) pthread_join(tids[t], NULL);
            if (pargs[t].local_min_diff < p_lo) p_lo = pargs[t].local_min_diff;
            if (pargs[t].local_max_diff > p_hi) p_hi = pargs[t].local_max_diff;
        }
        double base = cv1[0];
        for (uint32_t i = 0; i < n_closed; i++) cv1[i] -= base;
        double *tmp = cv0; cv0 = cv1; cv1 = tmp;
        p_iters = it + 1;
        if (2.0 * (p_hi - p_lo) < 1e-11) break;
    }

    /* Center potentials so min = 0 and quantize to int32_t */
    double min_cv = cv0[0], max_cv = cv0[0];
    for (uint32_t i = 1; i < n_closed; i++) {
        if (cv0[i] < min_cv) min_cv = cv0[i];
        if (cv0[i] > max_cv) max_cv = cv0[i];
    }
    int32_t *v_int = (int32_t *)malloc((size_t)n_closed * sizeof(int32_t));
    if (!v_int) die("OOM v_int");
    int64_t v_min_i = INT64_MAX, v_max_i = INT64_MIN;
    for (uint32_t i = 0; i < n_closed; i++) {
        int64_t val = llround((cv0[i] - min_cv) * (double)S);
        assert(val >= INT32_MIN && val <= INT32_MAX);
        v_int[i] = (int32_t)val;
        if (val < v_min_i) v_min_i = val;
        if (val > v_max_i) v_max_i = val;
    }

    /* Exact integer Bellman gap check (using __int128) */
    __int128 max_lhs = -((__int128)1 << 120);
    for (uint32_t i = 0; i < n_closed; i++) {
        __int128 lhs = (__int128)S * (__int128)c_costsum[i]
                     + (__int128)v_int[c_n0[i]] + (__int128)v_int[c_n1[i]]
                     - 2 * (__int128)v_int[i];
        if (lhs > max_lhs) max_lhs = lhs;
    }
    int64_t gap = (int64_t)max_lhs;
    assert((__int128)gap == max_lhs && gap > 0);

    /* Safe integer Bellman tightening passes to shave ULP off gap */
    int32_t *v_tmp = (int32_t *)malloc((size_t)n_closed * sizeof(int32_t));
    if (!v_tmp) die("OOM v_tmp");
    for (int pass = 0; pass < 10; pass++) {
        memcpy(v_tmp, v_int, (size_t)n_closed * sizeof(int32_t));
        int64_t target = gap - 1;
        int changed = 0;
        for (uint32_t i = 0; i < n_closed; i++) {
            __int128 req2 = (__int128)S * (__int128)c_costsum[i]
                          + (__int128)v_tmp[c_n0[i]] + (__int128)v_tmp[c_n1[i]]
                          - (__int128)target;
            int64_t needed = (req2 >= 0) ? (int64_t)((req2 + 1) / 2) : (int64_t)(req2 / 2);
            if (needed > v_tmp[i] && needed <= v_max_i + 100 && needed <= INT32_MAX) {
                v_tmp[i] = (int32_t)needed;
                changed++;
            }
        }
        __int128 nmax = -((__int128)1 << 120);
        for (uint32_t i = 0; i < n_closed; i++) {
            __int128 lhs = (__int128)S * (__int128)c_costsum[i]
                         + (__int128)v_tmp[c_n0[i]] + (__int128)v_tmp[c_n1[i]]
                         - 2 * (__int128)v_tmp[i];
            if (lhs > nmax) nmax = lhs;
        }
        if ((int64_t)nmax < gap) {
            memcpy(v_int, v_tmp, (size_t)n_closed * sizeof(int32_t));
            gap = (int64_t)nmax;
        } else {
            break;
        }
        if (changed == 0) break;
    }
    free(v_tmp);

    v_min_i = v_int[0]; v_max_i = v_int[0];
    for (uint32_t i = 1; i < n_closed; i++) {
        if (v_int[i] < v_min_i) v_min_i = v_int[i];
        if (v_int[i] > v_max_i) v_max_i = v_int[i];
    }

    /* Final strict integer verification */
    for (uint32_t i = 0; i < n_closed; i++) {
        __int128 lhs = (__int128)S * (__int128)c_costsum[i]
                     + (__int128)v_int[c_n0[i]] + (__int128)v_int[c_n1[i]]
                     - 2 * (__int128)v_int[i];
        assert(lhs <= (__int128)gap);
    }

    uint64_t g_red = gcd_u64((uint64_t)gap, (uint64_t)S);
    double t_total = now_sec() - t_start;

    printf("RESULT w=%d Cmax=%d K_bal=%d N_full=%u N_closed=%u (%.2f%%) ",
           w, Cmax, K_bal, N, n_closed, 100.0 * (double)n_closed / (double)N);
    printf("vi_it=%d 2*vi_hi=%.8f pe_it=%d 2*pe_hi=%.10f ",
           vi_iters, 2.0 * vi_hi, p_iters, 2.0 * p_hi);
    printf("S=%lld gap=%lld rat=%llu/%llu UB_9dp=",
           (long long)S, (long long)gap,
           (unsigned long long)((uint64_t)gap / g_red),
           (unsigned long long)((uint64_t)S / g_red));
    print_ub_decimal(gap, S, 9);
    printf(" v_span=[0,%lld] time=%.2fs peak_rss=%.1fMB\n",
           (long long)(v_max_i - v_min_i), t_total, peak_rss_mb());

    if (out_path) {
        FILE *fp = fopen(out_path, "wb");
        if (!fp) die("Cannot open output cert file");
        CertHeader hdr;
        hdr.magic = CERT_MAGIC;
        hdr.w = w;
        hdr.Cmax = Cmax;
        hdr.K_bal = K_bal;
        hdr.N_closed = n_closed;
        hdr.S = S;
        hdr.gap = gap;
        if (fwrite(&hdr, sizeof(hdr), 1, fp) != 1 ||
            fwrite(c_keys, sizeof(Key128), n_closed, fp) != n_closed ||
            fwrite(c_pi, 1, n_closed, fp) != n_closed ||
            fwrite(v_int, sizeof(int32_t), n_closed, fp) != n_closed) {
            die("Error writing cert file");
        }
        fclose(fp);
        if (verbose) fprintf(stderr, "Wrote certificate to %s\n", out_path);
    }

    free(c_keys); free(c_pi); free(c_n0); free(c_n1); free(c_costsum);
    free(cv0); free(cv1); free(v_int);
    free(wargs); free(pargs); free(tids);
    return 0;
}
