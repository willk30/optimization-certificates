/* Fast C raw bitstring + exact O(n^2) Levenshtein DP audit + 10M-step Monte Carlo for large C91 certificates. */
#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define A_MAX_W 9
#define A_INF 99
#define A_OFF 20
#define A_ENC_INF 63
#define A_MAGIC 0x4339314652543031ULL

typedef struct { uint64_t lo, hi; } AKey;
typedef struct {
    uint64_t magic;
    int32_t w, Cmax, K_bal;
    uint32_t N_closed;
    int64_t S, gap;
} AHdr;

static inline uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline uint64_t a_hash(AKey k) {
    uint64_t s1 = k.lo + 0x9e3779b97f4a7c15ULL;
    s1 = (s1 ^ (s1 >> 30)) * 0xbf58476d1ce4e5b9ULL;
    uint64_t s2 = (k.hi ^ 0x517cc1b727220a95ULL) * 0x94d049bb133111ebULL;
    s2 ^= s2 >> 27;
    return (s1 ^ s2) * 0x94d049bb133111ebULL;
}

static uint64_t pack_side(const int *arr, uint32_t bits, int w) {
    uint64_t r = 0;
    for (int k = 1; k <= w; k++) {
        uint64_t e = (arr[k] == A_INF) ? A_ENC_INF : (uint64_t)(arr[k] + A_OFF);
        r = (r << 6) | e;
    }
    return (r << w) | (uint64_t)bits;
}

static AKey canon_swap(const int *R, const int *C, uint32_t xb, uint32_t yb, int w, int *swapped) {
    uint32_t mask = (1U << w) - 1U;
    uint64_t r0 = pack_side(R, xb, w), c0 = pack_side(C, yb, w);
    uint64_t r1 = pack_side(R, xb ^ mask, w), c1 = pack_side(C, yb ^ mask, w);
    AKey cands[4] = {{r0, c0}, {r1, c1}, {c0, r0}, {c1, r1}};
    int sw[4] = {0, 0, 1, 1};
    int best = 0;
    for (int i = 1; i < 4; i++) {
        if (cands[i].lo < cands[best].lo || (cands[i].lo == cands[best].lo && cands[i].hi < cands[best].hi)) {
            best = i;
        }
    }
    *swapped = sw[best];
    return cands[best];
}

static void raw_step(int dir, int bit, int w, int Cmax, int *R, int *C, uint32_t *xb, uint32_t *yb, int *d0_out) {
    int *Ra = (dir == 0) ? R : C;
    int *Ca = (dir == 0) ? C : R;
    uint32_t *xa = (dir == 0) ? xb : yb;
    uint32_t yv = (dir == 0) ? *yb : *xb;

    int nR[A_MAX_W + 1];
    nR[w] = (Ra[w] == A_INF) ? A_INF : (Ra[w] + 1);
    for (int k = w - 1; k >= 0; k--) {
        int yk = (int)((yv >> k) & 1U);
        int sub = (bit == yk) ? 0 : 1;
        int v = (Ra[k] == A_INF) ? A_INF : (Ra[k] + 1);
        if (nR[k + 1] != A_INF && nR[k + 1] + 1 < v) v = nR[k + 1] + 1;
        if (Ra[k + 1] != A_INF && Ra[k + 1] + sub < v) v = Ra[k + 1] + sub;
        nR[k] = v;
    }
    int d0 = nR[0];
    *d0_out = d0;
    int Rnew[A_MAX_W + 1], Cnew[A_MAX_W + 1];
    Rnew[0] = 0; Cnew[0] = 0;
    for (int k = 1; k <= w; k++) Rnew[k] = (nR[k] == A_INF) ? A_INF : (nR[k] - d0);
    Cnew[1] = -d0;
    for (int k = 2; k <= w; k++) Cnew[k] = (Ca[k - 1] == A_INF) ? A_INF : (Ca[k - 1] - d0);
    if (Cmax < A_INF) {
        int mn = 0;
        for (int k = 1; k <= w; k++) {
            if (Rnew[k] != A_INF && Rnew[k] < mn) mn = Rnew[k];
            if (Cnew[k] != A_INF && Cnew[k] < mn) mn = Cnew[k];
        }
        for (int k = 1; k <= w; k++) {
            if (Rnew[k] != A_INF && Rnew[k] - mn > Cmax) Rnew[k] = A_INF;
            if (Cnew[k] != A_INF && Cnew[k] - mn > Cmax) Cnew[k] = A_INF;
        }
    }
    for (int k = 0; k <= w; k++) { Ra[k] = Rnew[k]; Ca[k] = Cnew[k]; }
    uint32_t mask = (1U << w) - 1U;
    *xa = ((*xa << 1) | (uint32_t)bit) & mask;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <cert.bin>\n", argv[0]); return 1; }
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) { perror("fopen"); return 1; }
    AHdr hdr;
    if (fread(&hdr, sizeof(hdr), 1, fp) != 1 || hdr.magic != A_MAGIC) {
        fprintf(stderr, "Bad cert\n"); return 1;
    }
    uint32_t N = hdr.N_closed;
    AKey *keys = (AKey *)malloc((size_t)N * sizeof(AKey));
    uint8_t *pi = (uint8_t *)malloc(N);
    if (!keys || !pi) { fprintf(stderr, "OOM\n"); return 1; }
    if (fread(keys, sizeof(AKey), N, fp) != N || fread(pi, 1, N, fp) != N) {
        fprintf(stderr, "Truncated read\n"); return 1;
    }
    fclose(fp);

    uint64_t ht_cap = 1024;
    while (ht_cap < (uint64_t)N * 2ULL) ht_cap <<= 1;
    uint32_t *ht = (uint32_t *)malloc((size_t)ht_cap * sizeof(uint32_t));
    memset(ht, 0xFF, (size_t)ht_cap * sizeof(uint32_t));
    uint64_t ht_mask = ht_cap - 1;
    for (uint32_t i = 0; i < N; i++) {
        uint64_t s = a_hash(keys[i]) & ht_mask;
        while (ht[s] != UINT32_MAX) s = (s + 1) & ht_mask;
        ht[s] = i;
    }

    uint64_t rng = 0x123456789ABCDEF0ULL;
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
        int R[A_MAX_W + 1], C[A_MAX_W + 1];
        R[0] = 0; C[0] = 0;
        for (int k = 1; k <= hdr.w; k++) { R[k] = A_INF; C[k] = A_INF; }
        uint32_t xb = 0, yb = 0;

        for (int step = 0; step < PSTEPS; step++) {
            int sw = 0;
            AKey ck = canon_swap(R, C, xb, yb, hdr.w, &sw);
            uint64_t slot = a_hash(ck) & ht_mask;
            while (ht[slot] != UINT32_MAX && !(keys[ht[slot]].lo == ck.lo && keys[ht[slot]].hi == ck.hi)) {
                slot = (slot + 1) & ht_mask;
            }
            assert(ht[slot] != UINT32_MAX);
            uint8_t pic = pi[ht[slot]];
            int act = sw ? (1 - pic) : pic;
            int d0 = 0;
            if (act == 0) { raw_step(0, X[i], hdr.w, hdr.Cmax, R, C, &xb, &yb, &d0); i++; }
            else { raw_step(1, Y[j], hdr.w, hdr.Cmax, R, C, &xb, &yb, &d0); j++; }
            B += d0;

            int exact = dp[i][j];
            if (B < exact) corner_viol++;
            if (B == exact) hits++;
            if (B - exact < min_slack) min_slack = B - exact;
            for (int k = 1; k <= hdr.w; k++) {
                if (R[k] != A_INF) {
                    if (k > j) uninit_err++;
                    else if (B + R[k] < dp[i][j - k]) leg_viol++;
                }
                if (C[k] != A_INF) {
                    if (k > i) uninit_err++;
                    else if (B + C[k] < dp[i - k][j]) leg_viol++;
                }
            }
        }
    }
    printf("RAW DP AUDIT [%s]: steps=%d corner_viol=%lld leg_viol=%lld uninit_err=%lld min_slack=%lld exact_hits=%lld\n",
           argv[1], PAIRS * PSTEPS, corner_viol, leg_viol, uninit_err, min_slack, hits);
    assert(corner_viol == 0 && leg_viol == 0 && uninit_err == 0);

    /* 20 streams x 1,000,000 steps = 20M steps Monte Carlo */
    const int STREAMS = 20, SSTEPS = 1000000;
    double rates[20], sum = 0.0;
    for (int s = 0; s < STREAMS; s++) {
        long long B = 0;
        int R[A_MAX_W + 1], C[A_MAX_W + 1];
        R[0] = 0; C[0] = 0;
        for (int k = 1; k <= hdr.w; k++) { R[k] = A_INF; C[k] = A_INF; }
        uint32_t xb = 0, yb = 0;
        for (int step = 0; step < SSTEPS; step++) {
            int sw = 0;
            AKey ck = canon_swap(R, C, xb, yb, hdr.w, &sw);
            uint64_t slot = a_hash(ck) & ht_mask;
            while (ht[slot] != UINT32_MAX && !(keys[ht[slot]].lo == ck.lo && keys[ht[slot]].hi == ck.hi)) {
                slot = (slot + 1) & ht_mask;
            }
            assert(ht[slot] != UINT32_MAX);
            uint8_t pic = pi[ht[slot]];
            int act = sw ? (1 - pic) : pic;
            int bit = (int)(splitmix64(&rng) & 1ULL);
            int d0 = 0;
            raw_step(act, bit, hdr.w, hdr.Cmax, R, C, &xb, &yb, &d0);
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

    free(keys); free(pi); free(ht);
    return 0;
}
