/* Independent zero-float __int128 verifier + 6 negative controls for C91U6401 certificates.
 * Deliberately shares zero source/header files with lfrontier_u64.c. */

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define V_MAX_W 10
#define V_INF 99
#define V_SHARDS 256
#define V_MAGIC 0x4339315536343031ULL

typedef struct {
    uint64_t magic;
    int32_t w;
    int32_t mode;
    uint64_t N_closed;
    int64_t S;
    int64_t gap;
    uint64_t flags;
} VHdr;

typedef struct {
    uint32_t *ht;
    uint32_t ht_cap;
    uint32_t count;
} VBucket;

typedef struct {
    uint32_t *pref;
    uint32_t ntab;
    int shift;
    uint64_t N;
} VSorted;

typedef struct {
    int ok;
    const char *reason;
    int64_t min_slack;
    uint64_t tight_cnt;
    int found_tight_diff;
    uint64_t tight_idx;
    uint64_t tight_child;
    int found_flip_bad;
    uint64_t flip_idx;
} VCheckRes;

static double v_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

/* Deliberately independent hash mixer */
static inline uint64_t v_hash(uint64_t x) {
    x = (x ^ (x >> 33)) * 0xff51afd7ed558ccdULL;
    x = (x ^ (x >> 33)) * 0xc4ceb9fe1a85ec53ULL;
    return x ^ (x >> 33);
}

static inline uint32_t v_pack_side(const int *arr, uint32_t bits, int w) {
    uint32_t res = 0;
    int seen_inf = 0;
    for (int k = 1; k <= w; k++) {
        uint32_t code;
        if (arr[k] == V_INF) {
            code = 3U;
            seen_inf = 1;
        } else {
            if (seen_inf) return UINT32_MAX;
            int d = arr[k] - arr[k - 1];
            if (d < -1 || d > 1) return UINT32_MAX;
            code = (uint32_t)(d + 1);
        }
        res = (res << 2) | code;
    }
    return (res << w) | (bits & ((1U << w) - 1U));
}

static inline int v_unpack_side(uint32_t side, int w, int *arr, uint32_t *bits_out) {
    uint32_t mask = (1U << w) - 1U;
    *bits_out = side & mask;
    uint32_t t = side >> w;
    int codes[V_MAX_W + 1];
    for (int k = w; k >= 1; k--) {
        codes[k] = (int)(t & 3U);
        t >>= 2;
    }
    if (t != 0U) return 0;
    arr[0] = 0;
    int seen_inf = 0;
    for (int k = 1; k <= w; k++) {
        if (codes[k] == 3) {
            seen_inf = 1;
            arr[k] = V_INF;
        } else {
            if (seen_inf) return 0; /* non-contiguous INF */
            arr[k] = arr[k - 1] + (codes[k] - 1);
        }
    }
    return 1;
}

static inline uint64_t v_canon(const int *R, const int *C, uint32_t xb, uint32_t yb, int w) {
    int sh = 3 * w;
    uint32_t mask = (1U << w) - 1U;
    uint32_t r0 = v_pack_side(R, xb, w);
    uint32_t c0 = v_pack_side(C, yb, w);
    if (r0 == UINT32_MAX || c0 == UINT32_MAX) return UINT64_MAX;
    uint32_t r1 = r0 ^ mask;
    uint32_t c1 = c0 ^ mask;
    uint64_t cands[4] = {
        ((uint64_t)r0 << sh) | c0,
        ((uint64_t)r1 << sh) | c1,
        ((uint64_t)c0 << sh) | r0,
        ((uint64_t)c1 << sh) | r1
    };
    uint64_t best = cands[0];
    for (int i = 1; i < 4; i++) if (cands[i] < best) best = cands[i];
    return best;
}

static inline int v_unpack_key(uint64_t key, int w, int *R, int *C, uint32_t *xb, uint32_t *yb) {
    int sh = 3 * w;
    if (sh < 64 && (key >> (2 * sh)) != 0ULL) return 0;
    uint32_t side_mask = (1U << sh) - 1U;
    uint32_t r = (uint32_t)(key >> sh);
    uint32_t c = (uint32_t)(key & side_mask);
    return v_unpack_side(r, w, R, xb) && v_unpack_side(c, w, C, yb);
}

static inline int v_step(const int *R_in, const int *C_in, uint32_t xb_in, uint32_t yb_in,
                         int dir, uint32_t bit, int w, int *cost_out, uint64_t *nk_out) {
    const int *R = (dir == 0) ? R_in : C_in;
    const int *C = (dir == 0) ? C_in : R_in;
    uint32_t xb = (dir == 0) ? xb_in : yb_in;
    uint32_t yb = (dir == 0) ? yb_in : xb_in;

    int dp[V_MAX_W + 1];
    dp[w] = (R[w] == V_INF) ? V_INF : (R[w] + 1);
    for (int k = w - 1; k >= 0; k--) {
        uint32_t opp = (yb >> k) & 1U;
        int match = (bit == opp) ? 0 : 1;
        int best = V_INF;
        if (R[k] != V_INF && R[k] + 1 < best) best = R[k] + 1;
        if (dp[k + 1] != V_INF && dp[k + 1] + 1 < best) best = dp[k + 1] + 1;
        if (R[k + 1] != V_INF && R[k + 1] + match < best) best = R[k + 1] + match;
        dp[k] = best;
    }
    int d0 = dp[0];
    if (d0 < -1 || d0 > 1) return 0;
    *cost_out = d0;

    int Rn[V_MAX_W + 1], Cn[V_MAX_W + 1];
    Rn[0] = 0; Cn[0] = 0;
    for (int k = 1; k <= w; k++) Rn[k] = (dp[k] == V_INF) ? V_INF : (dp[k] - d0);
    Cn[1] = -d0;
    for (int k = 2; k <= w; k++) Cn[k] = (C[k - 1] == V_INF) ? V_INF : (C[k - 1] - d0);

    uint32_t mask = (1U << w) - 1U;
    uint32_t nxb = ((xb << 1) | bit) & mask;
    uint64_t nk = (dir == 0) ? v_canon(Rn, Cn, nxb, yb, w) : v_canon(Cn, Rn, yb, nxb, w);
    if (nk == UINT64_MAX) return 0;
    *nk_out = nk;
    return 1;
}

static inline int v_strict_lex(const int *R, const int *C, int w) {
    for (int k = w; k >= 1; k--) {
        if (R[k] < C[k]) return 0;
        if (C[k] < R[k]) return 1;
    }
    return 0;
}

static inline uint64_t bucket_lookup(const VBucket *bk, const uint64_t *keys, uint64_t key) {
    uint64_t h = v_hash(key);
    const VBucket *b = &bk[(uint32_t)(h >> 56)];
    uint32_t mask = b->ht_cap - 1U;
    uint32_t slot = (uint32_t)(h & mask);
    while (b->ht[slot] != UINT32_MAX) {
        uint32_t gid = b->ht[slot];
        if (keys[gid] == key) return (uint64_t)gid;
        slot = (slot + 1U) & mask;
    }
    return UINT64_MAX;
}

static inline uint64_t sorted_lookup(const VSorted *vs, const uint64_t *keys, uint64_t key) {
    uint64_t p = key >> vs->shift;
    if (p >= vs->ntab) return UINT64_MAX;
    uint32_t lo = vs->pref[(uint32_t)p];
    uint32_t hi = vs->pref[(uint32_t)p + 1U];
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        uint64_t km = keys[mid];
        if (km == key) return (uint64_t)mid;
        if (km < key) lo = mid + 1U;
        else hi = mid;
    }
    return UINT64_MAX;
}

static inline uint64_t lookup_key(const VBucket *bk, const VSorted *vs, const uint64_t *keys, uint64_t key) {
    return vs ? sorted_lookup(vs, keys, key) : bucket_lookup(bk, keys, key);
}

typedef struct {
    const VHdr *hdr;
    const uint64_t *keys;
    const uint8_t *pi;
    const int32_t *v;
    const VBucket *bk;
    const VSorted *vs;
    uint64_t dropped_gid;
    int64_t gap_override;
    int search_extras;
    int allow_action_check;
} VShared;

typedef struct {
    const VShared *sh;
    uint64_t lo, hi;
    int ok;
    const char *reason;
    int64_t min_slack;
    uint64_t tight_cnt;
    int found_tight_diff;
    uint64_t tight_idx;
    uint64_t tight_child;
    int found_flip_bad;
    uint64_t flip_idx;
    uint64_t checked;
} VWorkerArg;

static atomic_uint g_next_chunk;

static void *v_worker(void *arg) {
    VWorkerArg *wa = (VWorkerArg *)arg;
    const VShared *s = wa->sh;
    const int w = s->hdr->w;
    const int has_pi = (s->hdr->flags & 1ULL) != 0ULL;
    const int64_t S = s->hdr->S;
    const int64_t gap = s->gap_override;
    const uint64_t N = s->hdr->N_closed;
    const int search_extras = s->search_extras;

    wa->ok = 1;
    wa->reason = NULL;
    wa->min_slack = INT64_MAX;
    wa->tight_cnt = 0;
    wa->found_tight_diff = 0;
    wa->found_flip_bad = 0;
    wa->checked = 0;

    int R[V_MAX_W + 1], C[V_MAX_W + 1];
    uint32_t xb, yb;
    const uint64_t BLK = 65536ULL;

    for (;;) {
        uint64_t b = (uint64_t)atomic_fetch_add(&g_next_chunk, 1U);
        uint64_t i0 = b * BLK;
        if (i0 >= N) break;
        uint64_t i1 = i0 + BLK;
        if (i1 > N) i1 = N;

        for (uint64_t i = i0; i < i1; i++) {
            uint64_t k = s->keys[i];
            if (!v_unpack_key(k, w, R, C, &xb, &yb)) {
                wa->ok = 0; wa->reason = "Invalid state key"; return NULL;
            }
            if (v_canon(R, C, xb, yb, w) != k) {
                wa->ok = 0; wa->reason = "Non-canonical key"; return NULL;
            }
            int act = has_pi ? (int)s->pi[i] : v_strict_lex(R, C, w);
            if (act != 0 && act != 1) {
                wa->ok = 0; wa->reason = "Invalid action"; return NULL;
            }

            int c0 = 0, c1 = 0;
            uint64_t k0 = 0, k1 = 0;
            if (!v_step(R, C, xb, yb, act, 0U, w, &c0, &k0) ||
                !v_step(R, C, xb, yb, act, 1U, w, &c1, &k1)) {
                wa->ok = 0; wa->reason = "Transition failed"; return NULL;
            }
            uint64_t n0 = lookup_key(s->bk, s->vs, s->keys, k0);
            uint64_t n1 = lookup_key(s->bk, s->vs, s->keys, k1);
            if (n0 == UINT64_MAX || n1 == UINT64_MAX || n0 == s->dropped_gid || n1 == s->dropped_gid) {
                wa->ok = 0; wa->reason = "Closure violation: missing successor"; return NULL;
            }
            __int128 lhs = (__int128)S * (__int128)(c0 + c1)
                         + (__int128)s->v[n0] + (__int128)s->v[n1];
            __int128 rhs = 2 * (__int128)s->v[i] + (__int128)gap;
            if (lhs > rhs) {
                wa->ok = 0; wa->reason = "Bellman inequality violated (lhs > rhs)"; return NULL;
            }
            wa->checked++;
            __int128 sl128 = rhs - lhs;
            int64_t sl = (sl128 > INT64_MAX) ? INT64_MAX : (int64_t)sl128;
            if (sl < wa->min_slack) wa->min_slack = sl;
            if (sl == 0) {
                wa->tight_cnt++;
                if (search_extras && !wa->found_tight_diff) {
                    if (n0 != i) { wa->found_tight_diff = 1; wa->tight_idx = i; wa->tight_child = n0; }
                    else if (n1 != i) { wa->found_tight_diff = 1; wa->tight_idx = i; wa->tight_child = n1; }
                }
            }
            if (search_extras && !wa->found_flip_bad) {
                int alt = 1 - act;
                int ac0 = 0, ac1 = 0;
                uint64_t ak0 = 0, ak1 = 0;
                if (v_step(R, C, xb, yb, alt, 0U, w, &ac0, &ak0) &&
                    v_step(R, C, xb, yb, alt, 1U, w, &ac1, &ak1)) {
                    uint64_t an0 = lookup_key(s->bk, s->vs, s->keys, ak0);
                    uint64_t an1 = lookup_key(s->bk, s->vs, s->keys, ak1);
                    if (an0 == UINT64_MAX || an1 == UINT64_MAX) {
                        wa->found_flip_bad = 1; wa->flip_idx = i;
                    } else {
                        __int128 alhs = (__int128)S * (__int128)(ac0 + ac1)
                                      + (__int128)s->v[an0] + (__int128)s->v[an1];
                        if (alhs > rhs) { wa->found_flip_bad = 1; wa->flip_idx = i; }
                    }
                }
            }
        }
    }
    return NULL;
}

static VCheckRes run_vcheck(const VHdr *hdr, const uint64_t *keys, const uint8_t *pi,
                            const int32_t *v, const VBucket *bk, const VSorted *vs, uint64_t dropped_gid,
                            int64_t gap_override, int threads, int search_extras) {
    VCheckRes res;
    memset(&res, 0, sizeof(res));
    res.ok = 1;
    res.min_slack = INT64_MAX;

    if (threads < 1 || hdr->N_closed == 0 || hdr->S <= 0) {
        res.ok = 0;
        res.reason = "Invalid thread count, N, or S";
        return res;
    }

    int R0[V_MAX_W + 1], C0[V_MAX_W + 1];
    R0[0] = 0; C0[0] = 0;
    for (int k = 1; k <= hdr->w; k++) { R0[k] = V_INF; C0[k] = V_INF; }
    uint64_t empty_k = v_canon(R0, C0, 0U, 0U, hdr->w);
    uint64_t empty_gid = lookup_key(bk, vs, keys, empty_k);
    if (empty_gid == UINT64_MAX || empty_gid == dropped_gid) {
        res.ok = 0;
        res.reason = "Initial state s_empty missing";
        return res;
    }

    VShared sh = { hdr, keys, pi, v, bk, vs, dropped_gid, gap_override, search_extras, 0 };
    VWorkerArg *wa = (VWorkerArg *)calloc((size_t)threads, sizeof(VWorkerArg));
    pthread_t *tids = (pthread_t *)calloc((size_t)threads, sizeof(pthread_t));
    atomic_store(&g_next_chunk, 0U);
    for (int t = 0; t < threads; t++) {
        wa[t].sh = &sh;
        pthread_create(&tids[t], NULL, v_worker, &wa[t]);
    }
    uint64_t total_checked = 0;
    for (int t = 0; t < threads; t++) {
        pthread_join(tids[t], NULL);
        total_checked += wa[t].checked;
        if (!wa[t].ok && res.ok) { res.ok = 0; res.reason = wa[t].reason; }
        res.tight_cnt += wa[t].tight_cnt;
        if (wa[t].min_slack < res.min_slack) res.min_slack = wa[t].min_slack;
        if (wa[t].found_tight_diff && !res.found_tight_diff) {
            res.found_tight_diff = 1;
            res.tight_idx = wa[t].tight_idx;
            res.tight_child = wa[t].tight_child;
        }
        if (wa[t].found_flip_bad && !res.found_flip_bad) {
            res.found_flip_bad = 1;
            res.flip_idx = wa[t].flip_idx;
        }
    }
    free(wa); free(tids);
    if (res.ok && total_checked != hdr->N_closed) {
        res.ok = 0;
        res.reason = "Incomplete row coverage";
    }
    return res;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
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
    const char *path = NULL;
    int threads = 28;
    int neg = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--negative-controls") == 0) neg = 1;
        else if (strcmp(argv[i], "-t") == 0 && i + 1 < argc) threads = atoi(argv[++i]);
        else if (!path) path = argv[i];
        else { fprintf(stderr, "Usage: %s <cert.bin> [-t threads] [--negative-controls]\n", argv[0]); return 1; }
    }
    if (!path) { fprintf(stderr, "Usage: %s <cert.bin> [-t threads] [--negative-controls]\n", argv[0]); return 1; }
    if (threads < 1 || threads > 256) {
        fprintf(stderr, "Invalid thread count: %d (must be 1..256)\n", threads);
        return 1;
    }

    double t0 = v_now();
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen"); return 1; }
    VHdr hdr;
    if (fread(&hdr, sizeof(hdr), 1, fp) != 1 || hdr.magic != V_MAGIC || hdr.w < 2 || hdr.w > V_MAX_W ||
        hdr.mode < 0 || hdr.mode > 3 ||
        hdr.S <= 0 || hdr.gap < 0 || hdr.N_closed == 0 || hdr.N_closed >= (uint64_t)UINT32_MAX ||
        hdr.flags != ((hdr.mode == 3) ? 0ULL : 1ULL)) {
        fprintf(stderr, "Bad header\n"); return 1;
    }
    uint64_t N = hdr.N_closed;
    int has_pi = (hdr.flags & 1ULL) != 0ULL;

    uint64_t *keys = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
    uint8_t *pi = has_pi ? (uint8_t *)malloc((size_t)N) : NULL;
    int32_t *v = (int32_t *)malloc((size_t)N * sizeof(int32_t));
    if (!keys || (has_pi && !pi) || !v) { fprintf(stderr, "OOM reading cert\n"); return 1; }
    if (fread(keys, sizeof(uint64_t), (size_t)N, fp) != (size_t)N) { fprintf(stderr, "Read keys fail\n"); return 1; }
    if (has_pi && fread(pi, 1, (size_t)N, fp) != (size_t)N) { fprintf(stderr, "Read pi fail\n"); return 1; }
    if (fread(v, sizeof(int32_t), (size_t)N, fp) != (size_t)N) { fprintf(stderr, "Read v fail\n"); return 1; }
    if (fgetc(fp) != EOF) { fprintf(stderr, "Trailing bytes in cert file\n"); return 1; }
    fclose(fp);

    /* Check if keys are strictly sorted and within range (enables zero-hash-table fast path) */
    int bits = 6 * hdr.w;
    int is_sorted = (bits < 64) ? ((keys[N - 1] >> bits) == 0ULL) : 1;
    if (is_sorted) {
        for (uint64_t i = 1; i < N; i++) {
            if (keys[i - 1] >= keys[i]) { is_sorted = 0; break; }
        }
    }

    VBucket bk[V_SHARDS];
    memset(bk, 0, sizeof(bk));
    VSorted vs_data;
    const VSorted *vs = NULL;

    if (is_sorted) {
        int shift = (bits > 24) ? (bits - 24) : 0;
        uint32_t ntab = 1U << (bits - shift);
        vs_data.pref = (uint32_t *)malloc(((size_t)ntab + 1U) * sizeof(uint32_t));
        if (!vs_data.pref) { fprintf(stderr, "OOM sorted prefix\n"); return 1; }
        uint32_t cur = 0;
        for (uint32_t p = 0; p < ntab; p++) {
            while (cur < (uint32_t)N && (uint32_t)(keys[cur] >> shift) < p) cur++;
            vs_data.pref[p] = cur;
        }
        vs_data.pref[ntab] = (uint32_t)N;
        vs_data.ntab = ntab;
        vs_data.shift = shift;
        vs_data.N = N;
        vs = &vs_data;
    } else {
        for (uint64_t i = 0; i < N; i++) {
            uint32_t b = (uint32_t)(v_hash(keys[i]) >> 56);
            bk[b].count++;
        }
        for (int b = 0; b < V_SHARDS; b++) {
            uint32_t hc = 64U;
            while ((uint64_t)hc * 65ULL < (uint64_t)bk[b].count * 100ULL) hc <<= 1;
            bk[b].ht_cap = hc;
            bk[b].ht = (uint32_t *)malloc((size_t)hc * sizeof(uint32_t));
            if (!bk[b].ht) { fprintf(stderr, "OOM bucket ht\n"); return 1; }
            memset(bk[b].ht, 0xFF, (size_t)hc * sizeof(uint32_t));
        }
        for (uint64_t i = 0; i < N; i++) {
            uint64_t h = v_hash(keys[i]);
            VBucket *b = &bk[(uint32_t)(h >> 56)];
            uint32_t mask = b->ht_cap - 1U;
            uint32_t slot = (uint32_t)(h & mask);
            while (b->ht[slot] != UINT32_MAX) {
                if (keys[b->ht[slot]] == keys[i]) {
                    fprintf(stderr, "FAIL: Duplicate key at %u and %llu\n", b->ht[slot], (unsigned long long)i);
                    return 1;
                }
                slot = (slot + 1U) & mask;
            }
            b->ht[slot] = (uint32_t)i;
        }
    }

    VCheckRes res = run_vcheck(&hdr, keys, pi, v, bk, vs, UINT64_MAX, hdr.gap, threads, neg);
    if (!res.ok) {
        fprintf(stderr, "VERIFY FAIL: %s\n", res.reason);
        return 1;
    }
    uint64_t g = gcd64((uint64_t)hdr.gap, (uint64_t)hdr.S);
    printf("VERIFY PASS [%s]: w=%d mode=%d sorted=%d N=%llu S=%lld gap=%lld rat=%llu/%llu UB_9dp=",
           path, hdr.w, hdr.mode, is_sorted, (unsigned long long)N, (long long)hdr.S, (long long)hdr.gap,
           (unsigned long long)((uint64_t)hdr.gap / g), (unsigned long long)((uint64_t)hdr.S / g));
    print_ceil_dec(hdr.gap, hdr.S, 9);
    printf(" min_slack=%lld tight=%llu time=%.2fs\n",
           (long long)res.min_slack, (unsigned long long)res.tight_cnt, v_now() - t0);

    if (neg) {
        int np = 0;
        VCheckRes c1 = run_vcheck(&hdr, keys, pi, v, bk, vs, UINT64_MAX, hdr.gap - 1, threads, 0);
        printf("  NC1 (gap - 1): rejected=%s (%s)\n", !c1.ok ? "YES" : "NO", c1.ok ? "none" : c1.reason);
        if (!c1.ok) np++;

        assert(res.found_tight_diff);
        uint64_t st = res.tight_idx, ch = res.tight_child;
        v[st] -= 1;
        VCheckRes c2 = run_vcheck(&hdr, keys, pi, v, bk, vs, UINT64_MAX, hdr.gap, threads, 0);
        v[st] += 1;
        printf("  NC2 (v[tight] - 1 at %llu): rejected=%s (%s)\n", (unsigned long long)st, !c2.ok ? "YES" : "NO", c2.ok ? "none" : c2.reason);
        if (!c2.ok) np++;

        v[ch] += 1;
        VCheckRes c3 = run_vcheck(&hdr, keys, pi, v, bk, vs, UINT64_MAX, hdr.gap, threads, 0);
        v[ch] -= 1;
        printf("  NC3 (v[child_of_tight] + 1 at %llu): rejected=%s (%s)\n", (unsigned long long)ch, !c3.ok ? "YES" : "NO", c3.ok ? "none" : c3.reason);
        if (!c3.ok) np++;

        /* NC4: flipped action at flip_idx */
        assert(res.found_flip_bad);
        uint64_t fb = res.flip_idx;
        if (has_pi) {
            pi[fb] = 1U - pi[fb];
            VCheckRes c4 = run_vcheck(&hdr, keys, pi, v, bk, vs, UINT64_MAX, hdr.gap, threads, 0);
            pi[fb] = 1U - pi[fb];
            printf("  NC4 (flip pi[%llu]): rejected=%s (%s)\n", (unsigned long long)fb, !c4.ok ? "YES" : "NO", c4.ok ? "none" : c4.reason);
            if (!c4.ok) np++;
        } else {
            /* Single-state opposite-action check for strict_lex */
            int R[V_MAX_W + 1], C[V_MAX_W + 1]; uint32_t xb, yb;
            v_unpack_key(keys[fb], hdr.w, R, C, &xb, &yb);
            int alt = 1 - v_strict_lex(R, C, hdr.w);
            int ac0 = 0, ac1 = 0; uint64_t ak0 = 0, ak1 = 0;
            int ok_flip = 1;
            const char *fwhy = "none";
            if (!v_step(R, C, xb, yb, alt, 0U, hdr.w, &ac0, &ak0) ||
                !v_step(R, C, xb, yb, alt, 1U, hdr.w, &ac1, &ak1)) {
                ok_flip = 0; fwhy = "Transition failed";
            } else {
                uint64_t an0 = lookup_key(bk, vs, keys, ak0), an1 = lookup_key(bk, vs, keys, ak1);
                if (an0 == UINT64_MAX || an1 == UINT64_MAX) { ok_flip = 0; fwhy = "Closure violation"; }
                else {
                    __int128 alhs = (__int128)hdr.S * (ac0 + ac1) + v[an0] + v[an1];
                    __int128 rhs = 2 * (__int128)v[fb] + hdr.gap;
                    if (alhs > rhs) { ok_flip = 0; fwhy = "Bellman inequality violated"; }
                }
            }
            printf("  NC4 (flip strict_lex at %llu): rejected=%s (%s)\n", (unsigned long long)fb, !ok_flip ? "YES" : "NO", fwhy);
            if (!ok_flip) np++;
        }

        VCheckRes c5 = run_vcheck(&hdr, keys, pi, v, bk, vs, ch, hdr.gap, threads, 0);
        printf("  NC5 (drop reachable state %llu): rejected=%s (%s)\n", (unsigned long long)ch, !c5.ok ? "YES" : "NO", c5.ok ? "none" : c5.reason);
        if (!c5.ok) np++;

        int R0[V_MAX_W + 1], C0[V_MAX_W + 1]; R0[0] = 0; C0[0] = 0;
        for (int k = 1; k <= hdr.w; k++) { R0[k] = V_INF; C0[k] = V_INF; }
        uint64_t eid = lookup_key(bk, vs, keys, v_canon(R0, C0, 0U, 0U, hdr.w));
        VCheckRes c6 = run_vcheck(&hdr, keys, pi, v, bk, vs, eid, hdr.gap, threads, 0);
        printf("  NC6 (drop s_empty at %llu): rejected=%s (%s)\n", (unsigned long long)eid, !c6.ok ? "YES" : "NO", c6.ok ? "none" : c6.reason);
        if (!c6.ok) np++;

        printf("Negative controls passed: %d/6\n", np);
        if (np != 6) return 1;
    }

    if (vs) free(vs_data.pref);
    for (int b = 0; b < V_SHARDS; b++) free(bk[b].ht);
    free(keys); if (pi) free(pi); free(v);
    return 0;
}
