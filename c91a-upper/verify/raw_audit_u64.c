/* Independent raw bitstring + exact O(n^2) Levenshtein DP audit + 20M-step Monte Carlo for C91U6401 certs. */
#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define R_MAX_W 10
#define R_INF 99
#define R_SHARDS 256
#define R_MAGIC 0x4339315536343031ULL

typedef struct {
    uint64_t magic;
    int32_t w, mode;
    uint64_t N_closed;
    int64_t S, gap;
    uint64_t flags;
} RHdr;

typedef struct { uint32_t *ht; uint32_t ht_cap, count; } RBucket;

typedef struct {
    uint32_t *pref;
    uint32_t ntab;
    int shift;
} RSorted;

static inline uint64_t splitmix64(uint64_t *st) {
    uint64_t z = (*st += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t r_hash(uint64_t x) {
    x = (x ^ (x >> 33)) * 0xff51afd7ed558ccdULL;
    x = (x ^ (x >> 33)) * 0xc4ceb9fe1a85ec53ULL;
    return x ^ (x >> 33);
}

static uint32_t pack_side(const int *arr, uint32_t bits, int w) {
    uint32_t res = 0;
    int seen_inf = 0;
    for (int k = 1; k <= w; k++) {
        uint32_t enc;
        if (arr[k] == R_INF) { enc = 3U; seen_inf = 1; }
        else { assert(!seen_inf); int d = arr[k] - arr[k - 1]; assert(d >= -1 && d <= 1); enc = (uint32_t)(d + 1); }
        res = (res << 2) | enc;
    }
    return (res << w) | (bits & ((1U << w) - 1U));
}

static uint64_t canon_swap(const int *R, const int *C, uint32_t xb, uint32_t yb, int w,
                           int *swapped, int *Rcan, int *Ccan) {
    int sh = 3 * w;
    uint32_t mask = (1U << w) - 1U;
    uint32_t r0 = pack_side(R, xb, w), c0 = pack_side(C, yb, w);
    uint32_t r1 = r0 ^ mask, c1 = c0 ^ mask;
    uint64_t cands[4] = {
        ((uint64_t)r0 << sh) | c0,
        ((uint64_t)r1 << sh) | c1,
        ((uint64_t)c0 << sh) | r0,
        ((uint64_t)c1 << sh) | r1
    };
    int sw[4] = {0, 0, 1, 1};
    int best = 0;
    for (int i = 1; i < 4; i++) if (cands[i] < cands[best]) best = i;
    *swapped = sw[best];
    for (int k = 0; k <= w; k++) {
        Rcan[k] = sw[best] ? C[k] : R[k];
        Ccan[k] = sw[best] ? R[k] : C[k];
    }
    return cands[best];
}

static int strict_lex_dir(const int *R, const int *C, int w) {
    for (int k = w; k >= 1; k--) {
        if (R[k] < C[k]) return 0;
        if (C[k] < R[k]) return 1;
    }
    return 0;
}

static uint64_t lookup_gid(const RBucket *bk, const RSorted *rs, const uint64_t *keys, uint64_t key) {
    if (rs) {
        uint64_t p = key >> rs->shift;
        if (p >= rs->ntab) return UINT64_MAX;
        uint32_t lo = rs->pref[(uint32_t)p], hi = rs->pref[(uint32_t)p + 1U];
        while (lo < hi) {
            uint32_t mid = lo + ((hi - lo) >> 1);
            uint64_t km = keys[mid];
            if (km == key) return (uint64_t)mid;
            if (km < key) lo = mid + 1U;
            else hi = mid;
        }
        return UINT64_MAX;
    }
    uint64_t h = r_hash(key);
    const RBucket *b = &bk[(uint32_t)(h >> 56)];
    uint32_t m = b->ht_cap - 1U;
    uint32_t s = (uint32_t)(h & m);
    while (b->ht[s] != UINT32_MAX) {
        if (keys[b->ht[s]] == key) return (uint64_t)b->ht[s];
        s = (s + 1U) & m;
    }
    return UINT64_MAX;
}

static void raw_step(int dir, int bit, int w, int *R, int *C, uint32_t *xb, uint32_t *yb, int *d0_out) {
    int *Ra = (dir == 0) ? R : C;
    int *Ca = (dir == 0) ? C : R;
    uint32_t *xa = (dir == 0) ? xb : yb;
    uint32_t yv = (dir == 0) ? *yb : *xb;

    int nR[R_MAX_W + 1];
    nR[w] = (Ra[w] == R_INF) ? R_INF : (Ra[w] + 1);
    for (int k = w - 1; k >= 0; k--) {
        int yk = (int)((yv >> k) & 1U);
        int sub = (bit == yk) ? 0 : 1;
        int v = (Ra[k] == R_INF) ? R_INF : (Ra[k] + 1);
        if (nR[k + 1] != R_INF && nR[k + 1] + 1 < v) v = nR[k + 1] + 1;
        if (Ra[k + 1] != R_INF && Ra[k + 1] + sub < v) v = Ra[k + 1] + sub;
        nR[k] = v;
    }
    int d0 = nR[0];
    assert(d0 >= -1 && d0 <= 1);
    *d0_out = d0;
    int Rn[R_MAX_W + 1], Cn[R_MAX_W + 1];
    Rn[0] = 0; Cn[0] = 0;
    for (int k = 1; k <= w; k++) Rn[k] = (nR[k] == R_INF) ? R_INF : (nR[k] - d0);
    Cn[1] = -d0;
    for (int k = 2; k <= w; k++) Cn[k] = (Ca[k - 1] == R_INF) ? R_INF : (Ca[k - 1] - d0);
    for (int k = 0; k <= w; k++) { Ra[k] = Rn[k]; Ca[k] = Cn[k]; }
    uint32_t mask = (1U << w) - 1U;
    *xa = ((*xa << 1) | (uint32_t)bit) & mask;
}

int main(int argc, char **argv) {
    int no_load = 0;
    const char *path = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--no-cert-table") == 0) no_load = 1;
        else path = argv[i];
    }
    if (!path) { fprintf(stderr, "Usage: %s <cert.bin> [--no-cert-table]\n", argv[0]); return 1; }

    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen"); return 1; }
    RHdr hdr;
    if (fread(&hdr, sizeof(hdr), 1, fp) != 1 || hdr.magic != R_MAGIC) {
        fprintf(stderr, "Bad cert header\n"); return 1;
    }
    uint64_t N = hdr.N_closed;
    int has_pi = (hdr.flags & 1ULL) != 0ULL;
    assert(!no_load || !has_pi);

    uint64_t *keys = NULL;
    uint8_t *pi = NULL;
    RBucket bk[R_SHARDS];
    memset(bk, 0, sizeof(bk));
    RSorted rs_data;
    const RSorted *rs = NULL;
    if (!no_load) {
        keys = (uint64_t *)malloc((size_t)N * sizeof(uint64_t));
        pi = has_pi ? (uint8_t *)malloc((size_t)N) : NULL;
        if (!keys || (has_pi && !pi)) { fprintf(stderr, "OOM\n"); return 1; }
        if (fread(keys, sizeof(uint64_t), (size_t)N, fp) != (size_t)N) { fprintf(stderr, "Read keys fail\n"); return 1; }
        if (has_pi && fread(pi, 1, (size_t)N, fp) != (size_t)N) { fprintf(stderr, "Read pi fail\n"); return 1; }
        int bits = 6 * hdr.w;
        int is_sorted = (N > 0 && (bits >= 64 || (keys[N - 1] >> bits) == 0ULL));
        if (is_sorted) {
            for (uint64_t i = 1; i < N; i++) {
                if (keys[i - 1] >= keys[i]) { is_sorted = 0; break; }
            }
        }
        if (is_sorted) {
            int shift = (bits > 24) ? (bits - 24) : 0;
            uint32_t ntab = 1U << (bits - shift);
            rs_data.pref = (uint32_t *)malloc(((size_t)ntab + 1U) * sizeof(uint32_t));
            if (!rs_data.pref) { fprintf(stderr, "OOM rs_data\n"); return 1; }
            uint32_t cur = 0;
            for (uint32_t p = 0; p < ntab; p++) {
                while (cur < (uint32_t)N && (uint32_t)(keys[cur] >> shift) < p) cur++;
                rs_data.pref[p] = cur;
            }
            rs_data.pref[ntab] = (uint32_t)N;
            rs_data.ntab = ntab;
            rs_data.shift = shift;
            rs = &rs_data;
        } else {
            for (uint64_t i = 0; i < N; i++) bk[(uint32_t)(r_hash(keys[i]) >> 56)].count++;
            for (int b = 0; b < R_SHARDS; b++) {
                uint32_t hc = 64U;
                while ((uint64_t)hc * 65ULL < (uint64_t)bk[b].count * 100ULL) hc <<= 1;
                bk[b].ht_cap = hc;
                bk[b].ht = (uint32_t *)malloc((size_t)hc * sizeof(uint32_t));
                memset(bk[b].ht, 0xFF, (size_t)hc * sizeof(uint32_t));
            }
            for (uint64_t i = 0; i < N; i++) {
                uint64_t h = r_hash(keys[i]);
                RBucket *b = &bk[(uint32_t)(h >> 56)];
                uint32_t m = b->ht_cap - 1U;
                uint32_t s = (uint32_t)(h & m);
                while (b->ht[s] != UINT32_MAX) s = (s + 1U) & m;
                b->ht[s] = (uint32_t)i;
            }
        }
    }
    fclose(fp);

    uint64_t rng = 0xCAFEBABE12345678ULL;
    const int PAIRS = 250, PSTEPS = 250;
    int X[300], Y[300];
    static int dp[260][260];
    long long corner_viol = 0, leg_viol = 0, uninit_err = 0, hits = 0, min_slack = 1000000;

    for (int p = 0; p < PAIRS; p++) {
        for (int t = 0; t < PSTEPS + 5; t++) {
            X[t] = (int)(splitmix64(&rng) & 1ULL);
            Y[t] = (int)(splitmix64(&rng) & 1ULL);
        }
        for (int i = 0; i <= PSTEPS; i++) dp[i][0] = i;
        for (int j = 0; j <= PSTEPS; j++) dp[0][j] = j;
        for (int i = 1; i <= PSTEPS; i++) {
            for (int j = 1; j <= PSTEPS; j++) {
                int sub = dp[i - 1][j - 1] + (X[i - 1] == Y[j - 1] ? 0 : 1);
                int ins = dp[i][j - 1] + 1;
                int del = dp[i - 1][j] + 1;
                int m = sub < ins ? sub : ins;
                dp[i][j] = m < del ? m : del;
            }
        }
        int i = 0, j = 0, B = 0;
        int R[R_MAX_W + 1], C[R_MAX_W + 1], Rcan[R_MAX_W + 1], Ccan[R_MAX_W + 1];
        R[0] = 0; C[0] = 0;
        for (int k = 1; k <= hdr.w; k++) { R[k] = R_INF; C[k] = R_INF; }
        uint32_t xb = 0, yb = 0;

        for (int step = 0; step < PSTEPS; step++) {
            int sw = 0;
            uint64_t ck = canon_swap(R, C, xb, yb, hdr.w, &sw, Rcan, Ccan);
            int pic;
            if (!no_load) {
                uint64_t gid = lookup_gid(bk, rs, keys, ck);
                assert(gid != UINT64_MAX);
                pic = has_pi ? (int)pi[gid] : strict_lex_dir(Rcan, Ccan, hdr.w);
            } else {
                pic = strict_lex_dir(Rcan, Ccan, hdr.w);
            }
            int act = sw ? (1 - pic) : pic;
            int d0 = 0;
            if (act == 0) { raw_step(0, X[i], hdr.w, R, C, &xb, &yb, &d0); i++; }
            else { raw_step(1, Y[j], hdr.w, R, C, &xb, &yb, &d0); j++; }
            B += d0;

            int exact = dp[i][j];
            if (B < exact) corner_viol++;
            if (B == exact) hits++;
            if (B - exact < min_slack) min_slack = B - exact;
            for (int k = 1; k <= hdr.w; k++) {
                if (R[k] != R_INF) {
                    if (k > j) uninit_err++;
                    else if (B + R[k] < dp[i][j - k]) leg_viol++;
                }
                if (C[k] != R_INF) {
                    if (k > i) uninit_err++;
                    else if (B + C[k] < dp[i - k][j]) leg_viol++;
                }
            }
        }
    }
    printf("RAW DP AUDIT [%s]: steps=%d corner_viol=%lld leg_viol=%lld uninit_err=%lld min_slack=%lld exact_hits=%lld\n",
           path, PAIRS * PSTEPS, corner_viol, leg_viol, uninit_err, min_slack, hits);
    assert(corner_viol == 0 && leg_viol == 0 && uninit_err == 0);

    const int STREAMS = 20, SSTEPS = 1000000;
    double rates[20], sum = 0.0;
    for (int s = 0; s < STREAMS; s++) {
        long long B = 0;
        int R[R_MAX_W + 1], C[R_MAX_W + 1], Rcan[R_MAX_W + 1], Ccan[R_MAX_W + 1];
        R[0] = 0; C[0] = 0;
        for (int k = 1; k <= hdr.w; k++) { R[k] = R_INF; C[k] = R_INF; }
        uint32_t xb = 0, yb = 0;
        for (int step = 0; step < SSTEPS; step++) {
            int sw = 0;
            uint64_t ck = canon_swap(R, C, xb, yb, hdr.w, &sw, Rcan, Ccan);
            int pic;
            if (!no_load) {
                uint64_t gid = lookup_gid(bk, rs, keys, ck);
                assert(gid != UINT64_MAX);
                pic = has_pi ? (int)pi[gid] : strict_lex_dir(Rcan, Ccan, hdr.w);
            } else {
                pic = strict_lex_dir(Rcan, Ccan, hdr.w);
            }
            int act = sw ? (1 - pic) : pic;
            int bit = (int)(splitmix64(&rng) & 1ULL);
            int d0 = 0;
            raw_step(act, bit, hdr.w, R, C, &xb, &yb, &d0);
            B += d0;
        }
        rates[s] = 2.0 * (double)B / (double)SSTEPS;
        sum += rates[s];
    }
    double mean = sum / STREAMS, var = 0.0;
    for (int s = 0; s < STREAMS; s++) var += (rates[s] - mean) * (rates[s] - mean);
    double se = sqrt(var / (STREAMS * (STREAMS - 1)));
    double ub = (double)hdr.gap / (double)hdr.S;
    printf("STREAM MC (20 x 1M = 20M steps): mean=%.6f +- %.6f vs UB=%.6f (z=%+.2f)\n",
           mean, se, ub, (mean - ub) / se);

    if (!no_load) {
        if (rs) free(rs_data.pref);
        for (int b = 0; b < R_SHARDS; b++) free(bk[b].ht);
        free(keys); if (pi) free(pi);
    }
    return 0;
}
