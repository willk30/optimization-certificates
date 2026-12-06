/* Independent zero-float exact verifier + negative controls for L-Frontier C91 certificates.
 * Deliberately shares zero source/header files with lfrontier_c91.c. */

#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define V_MAX_W 9
#define V_INF 99
#define V_OFFSET 20
#define V_ENC_INF 63
#define EXPECTED_MAGIC 0x4339314652543031ULL

typedef struct {
    uint64_t lo;
    uint64_t hi;
} VKey;

typedef struct {
    uint64_t magic;
    int32_t w;
    int32_t Cmax;
    int32_t K_bal;
    uint32_t N_closed;
    int64_t S;
    int64_t gap;
} VHeader;

typedef struct {
    int ok;
    const char *fail_reason;
    uint64_t tight_count;
    int64_t min_slack;
    uint32_t first_tight_idx;
    uint32_t first_tight_diff_child;
    int found_tight_diff_child;
    uint32_t flip_bad_idx;
    int found_flip_bad;
} CheckResult;

static double v_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static uint64_t v_hash(VKey k) {
    uint64_t a = k.lo * 0x9e3779b97f4a7c15ULL;
    uint64_t b = (k.hi ^ 0xbf58476d1ce4e5b9ULL) * 0x94d049bb133111ebULL;
    a ^= a >> 30;
    b ^= b >> 27;
    return (a ^ b) * 0x517cc1b727220a95ULL ^ (a >> 17);
}

static uint64_t v_pack_side(const int *arr, uint32_t bits, int w) {
    uint64_t out = 0;
    for (int k = 1; k <= w; k++) {
        int val = arr[k];
        uint64_t code;
        if (val == V_INF) {
            code = V_ENC_INF;
        } else {
            if (val < -V_OFFSET || val > 62 - V_OFFSET) return UINT64_MAX;
            code = (uint64_t)(val + V_OFFSET);
        }
        out = (out << 6) | code;
    }
    return (out << w) | (uint64_t)bits;
}

static int v_unpack_side(uint64_t word, int w, int *arr, uint32_t *bits_out) {
    uint32_t mask = (1U << w) - 1U;
    *bits_out = (uint32_t)(word & mask);
    uint64_t t = word >> w;
    for (int k = w; k >= 1; k--) {
        uint64_t code = t & 63ULL;
        t >>= 6;
        if (code == V_ENC_INF) arr[k] = V_INF;
        else arr[k] = (int)code - V_OFFSET;
    }
    if (t != 0ULL) return 0; /* trailing bits must be zero */
    arr[0] = 0;
    return 1;
}

static VKey v_canon(const int *R, const int *C, uint32_t xb, uint32_t yb, int w) {
    uint32_t mask = (1U << w) - 1U;
    uint64_t r0 = v_pack_side(R, xb, w);
    uint64_t c0 = v_pack_side(C, yb, w);
    uint64_t r1 = v_pack_side(R, xb ^ mask, w);
    uint64_t c1 = v_pack_side(C, yb ^ mask, w);
    VKey cands[4] = {
        { r0, c0 },
        { r1, c1 },
        { c0, r0 },
        { c1, r1 }
    };
    VKey best = cands[0];
    for (int i = 1; i < 4; i++) {
        if (cands[i].lo < best.lo || (cands[i].lo == best.lo && cands[i].hi < best.hi)) {
            best = cands[i];
        }
    }
    return best;
}

/* Plain un-shortcutted DP transition for X (and Y by swapping R<->C, xb<->yb) */
static int v_step_dir(const int *R_in, const int *C_in, uint32_t xb_in, uint32_t yb_in,
                      int dir, uint32_t new_bit, int w, int Cmax, int *cost_out, VKey *next_key) {
    int R[V_MAX_W + 1], C[V_MAX_W + 1];
    uint32_t xb, yb;
    if (dir == 0) {
        for (int k = 0; k <= w; k++) { R[k] = R_in[k]; C[k] = C_in[k]; }
        xb = xb_in; yb = yb_in;
    } else {
        for (int k = 0; k <= w; k++) { R[k] = C_in[k]; C[k] = R_in[k]; }
        xb = yb_in; yb = xb_in;
    }

    int dp[V_MAX_W + 1];
    dp[w] = (R[w] == V_INF) ? V_INF : (R[w] + 1);
    for (int k = w - 1; k >= 0; k--) {
        uint32_t opp_bit = (yb >> k) & 1U;
        int match_cost = (new_bit == opp_bit) ? 0 : 1;
        int best = V_INF;
        if (R[k] != V_INF && R[k] + 1 < best) best = R[k] + 1;
        if (dp[k + 1] != V_INF && dp[k + 1] + 1 < best) best = dp[k + 1] + 1;
        if (R[k + 1] != V_INF && R[k + 1] + match_cost < best) best = R[k + 1] + match_cost;
        dp[k] = best;
    }
    if (dp[0] == V_INF) return 0;
    int d0 = dp[0];
    *cost_out = d0;

    int Rn[V_MAX_W + 1], Cn[V_MAX_W + 1];
    Rn[0] = 0; Cn[0] = 0;
    for (int k = 1; k <= w; k++) Rn[k] = (dp[k] == V_INF) ? V_INF : (dp[k] - d0);
    Cn[1] = -d0;
    for (int k = 2; k <= w; k++) Cn[k] = (C[k - 1] == V_INF) ? V_INF : (C[k - 1] - d0);

    if (Cmax < V_INF) {
        int mn = 0;
        for (int k = 1; k <= w; k++) {
            if (Rn[k] != V_INF && Rn[k] < mn) mn = Rn[k];
            if (Cn[k] != V_INF && Cn[k] < mn) mn = Cn[k];
        }
        for (int k = 1; k <= w; k++) {
            if (Rn[k] != V_INF && Rn[k] - mn > Cmax) Rn[k] = V_INF;
            if (Cn[k] != V_INF && Cn[k] - mn > Cmax) Cn[k] = V_INF;
        }
    }

    uint32_t mask = (1U << w) - 1U;
    uint32_t nxb = ((xb << 1) | new_bit) & mask;
    if (dir == 0) *next_key = v_canon(Rn, Cn, nxb, yb, w);
    else *next_key = v_canon(Cn, Rn, yb, nxb, w);
    return (next_key->lo != UINT64_MAX && next_key->hi != UINT64_MAX);
}

static uint32_t ht_lookup(const VKey *keys, const uint32_t *ht, uint64_t ht_mask, VKey k) {
    uint64_t slot = v_hash(k) & ht_mask;
    while (ht[slot] != UINT32_MAX) {
        uint32_t id = ht[slot];
        if (keys[id].lo == k.lo && keys[id].hi == k.hi) return id;
        slot = (slot + 1) & ht_mask;
    }
    return UINT32_MAX;
}

typedef struct {
    int w, Cmax;
    uint32_t N;
    int64_t S, gap;
    const VKey *keys;
    const uint8_t *pi;
    const int32_t *v;
    const uint32_t *ht;
    uint64_t ht_mask;
    uint32_t dropped_id; /* UINT32_MAX normally; set to >=0 in negative control */
    uint32_t lo, hi;
    int search_extras;

    int ok;
    const char *fail_reason;
    uint64_t tight_count;
    int64_t min_slack;
    uint32_t first_tight_idx;
    uint32_t first_tight_diff_child;
    int found_tight_diff_child;
    uint32_t flip_bad_idx;
    int found_flip_bad;
    uint64_t checked;
} VerWorkerArgs;

static void *verify_worker(void *arg) {
    VerWorkerArgs *wa = (VerWorkerArgs *)arg;
    wa->ok = 1;
    wa->fail_reason = NULL;
    wa->tight_count = 0;
    wa->min_slack = INT64_MAX;
    wa->found_tight_diff_child = 0;
    wa->found_flip_bad = 0;
    wa->checked = 0;

    int R[V_MAX_W + 1], C[V_MAX_W + 1];
    uint32_t xb, yb;

    for (uint32_t i = wa->lo; i < wa->hi; i++) {
        if (!v_unpack_side(wa->keys[i].lo, wa->w, R, &xb) ||
            !v_unpack_side(wa->keys[i].hi, wa->w, C, &yb)) {
            wa->ok = 0;
            wa->fail_reason = "Invalid packed key encoding";
            return NULL;
        }
        VKey ck = v_canon(R, C, xb, yb, wa->w);
        if (ck.lo != wa->keys[i].lo || ck.hi != wa->keys[i].hi) {
            wa->ok = 0;
            wa->fail_reason = "Non-canonical state key present";
            return NULL;
        }
        if (wa->pi[i] > 1U) {
            wa->ok = 0;
            wa->fail_reason = "Invalid action pi[i] not in {0,1}";
            return NULL;
        }

        int c0 = 0, c1 = 0;
        VKey k0, k1;
        if (!v_step_dir(R, C, xb, yb, wa->pi[i], 0, wa->w, wa->Cmax, &c0, &k0) ||
            !v_step_dir(R, C, xb, yb, wa->pi[i], 1, wa->w, wa->Cmax, &c1, &k1)) {
            wa->ok = 0;
            wa->fail_reason = "Transition DP failure";
            return NULL;
        }

        uint32_t n0 = ht_lookup(wa->keys, wa->ht, wa->ht_mask, k0);
        uint32_t n1 = ht_lookup(wa->keys, wa->ht, wa->ht_mask, k1);
        if (n0 == UINT32_MAX || n1 == UINT32_MAX || n0 == wa->dropped_id || n1 == wa->dropped_id) {
            wa->ok = 0;
            wa->fail_reason = "Closure violation: successor missing from certificate";
            return NULL;
        }

        __int128 lhs = (__int128)wa->S * (__int128)(c0 + c1)
                     + (__int128)wa->v[n0] + (__int128)wa->v[n1];
        __int128 rhs = 2 * (__int128)wa->v[i] + (__int128)wa->gap;
        if (lhs > rhs) {
            wa->ok = 0;
            wa->fail_reason = "Bellman inequality violated (lhs > rhs)";
            return NULL;
        }
        wa->checked++;
        __int128 slack = rhs - lhs;
        int64_t sl64 = (slack > INT64_MAX) ? INT64_MAX : (int64_t)slack;
        if (sl64 < wa->min_slack) wa->min_slack = sl64;
        if (sl64 == 0) {
            wa->tight_count++;
            if (wa->search_extras && !wa->found_tight_diff_child) {
                if (n0 != i) {
                    wa->found_tight_diff_child = 1;
                    wa->first_tight_idx = i;
                    wa->first_tight_diff_child = n0;
                } else if (n1 != i) {
                    wa->found_tight_diff_child = 1;
                    wa->first_tight_idx = i;
                    wa->first_tight_diff_child = n1;
                }
            }
        }

        if (wa->search_extras && !wa->found_flip_bad) {
            int alt = 1 - (int)wa->pi[i];
            int ac0 = 0, ac1 = 0;
            VKey ak0, ak1;
            if (v_step_dir(R, C, xb, yb, alt, 0, wa->w, wa->Cmax, &ac0, &ak0) &&
                v_step_dir(R, C, xb, yb, alt, 1, wa->w, wa->Cmax, &ac1, &ak1)) {
                uint32_t an0 = ht_lookup(wa->keys, wa->ht, wa->ht_mask, ak0);
                uint32_t an1 = ht_lookup(wa->keys, wa->ht, wa->ht_mask, ak1);
                if (an0 == UINT32_MAX || an1 == UINT32_MAX) {
                    wa->found_flip_bad = 1;
                    wa->flip_bad_idx = i;
                } else {
                    __int128 alhs = (__int128)wa->S * (__int128)(ac0 + ac1)
                                  + (__int128)wa->v[an0] + (__int128)wa->v[an1];
                    if (alhs > rhs) {
                        wa->found_flip_bad = 1;
                        wa->flip_bad_idx = i;
                    }
                }
            }
        }
    }
    return NULL;
}

static CheckResult run_check(int w, int Cmax, uint32_t N, int64_t S, int64_t gap,
                             const VKey *keys, const uint8_t *pi, const int32_t *v,
                             const uint32_t *ht, uint64_t ht_mask,
                             uint32_t dropped_id, int threads, int search_extras) {
    CheckResult cr;
    memset(&cr, 0, sizeof(cr));
    cr.ok = 1;
    cr.min_slack = INT64_MAX;

    if (N == 0 || S <= 0 || threads < 1) {
        cr.ok = 0;
        cr.fail_reason = "Invalid N, S, or thread count";
        return cr;
    }

    /* Check s_empty present and not dropped */
    int R0[V_MAX_W + 1], C0[V_MAX_W + 1];
    R0[0] = 0; C0[0] = 0;
    for (int k = 1; k <= w; k++) { R0[k] = V_INF; C0[k] = V_INF; }
    VKey empty_k = v_canon(R0, C0, 0, 0, w);
    uint32_t empty_id = ht_lookup(keys, ht, ht_mask, empty_k);
    if (empty_id == UINT32_MAX || empty_id == dropped_id) {
        cr.ok = 0;
        cr.fail_reason = "Initial state s_empty missing from certificate";
        return cr;
    }

    int nt = (N < 50000U) ? 1 : threads;
    VerWorkerArgs *wa = (VerWorkerArgs *)calloc((size_t)nt, sizeof(VerWorkerArgs));
    pthread_t *tids = (pthread_t *)calloc((size_t)nt, sizeof(pthread_t));
    uint32_t chunk = (N + (uint32_t)nt - 1U) / (uint32_t)nt;

    for (int t = 0; t < nt; t++) {
        uint32_t lo = (uint32_t)t * chunk;
        uint32_t hi = lo + chunk;
        if (lo > N) lo = N;
        if (hi > N) hi = N;
        wa[t].w = w; wa[t].Cmax = Cmax; wa[t].N = N; wa[t].S = S; wa[t].gap = gap;
        wa[t].keys = keys; wa[t].pi = pi; wa[t].v = v;
        wa[t].ht = ht; wa[t].ht_mask = ht_mask;
        wa[t].dropped_id = dropped_id;
        wa[t].lo = lo; wa[t].hi = hi;
        wa[t].search_extras = search_extras;
        if (nt == 1) verify_worker(&wa[0]);
        else pthread_create(&tids[t], NULL, verify_worker, &wa[t]);
    }
    uint64_t total_checked = 0;
    for (int t = 0; t < nt; t++) {
        if (nt > 1) pthread_join(tids[t], NULL);
        total_checked += wa[t].checked;
        if (!wa[t].ok && cr.ok) {
            cr.ok = 0;
            cr.fail_reason = wa[t].fail_reason;
        }
        cr.tight_count += wa[t].tight_count;
        if (wa[t].min_slack < cr.min_slack) cr.min_slack = wa[t].min_slack;
        if (wa[t].found_tight_diff_child && !cr.found_tight_diff_child) {
            cr.found_tight_diff_child = 1;
            cr.first_tight_idx = wa[t].first_tight_idx;
            cr.first_tight_diff_child = wa[t].first_tight_diff_child;
        }
        if (wa[t].found_flip_bad && !cr.found_flip_bad) {
            cr.found_flip_bad = 1;
            cr.flip_bad_idx = wa[t].flip_bad_idx;
        }
    }
    free(wa);
    free(tids);
    if (cr.ok && total_checked != (uint64_t)N) {
        cr.ok = 0;
        cr.fail_reason = "Incomplete row coverage";
    }
    return cr;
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
    int threads = 16;
    int neg_controls = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--negative-controls") == 0) neg_controls = 1;
        else if (strcmp(argv[i], "-t") == 0 && i + 1 < argc) threads = atoi(argv[++i]);
        else if (!path) path = argv[i];
        else {
            fprintf(stderr, "Usage: %s <cert.bin> [-t threads] [--negative-controls]\n", argv[0]);
            return 1;
        }
    }
    if (!path) {
        fprintf(stderr, "Usage: %s <cert.bin> [-t threads] [--negative-controls]\n", argv[0]);
        return 1;
    }
    if (threads < 1 || threads > 256) {
        fprintf(stderr, "Invalid thread count: %d (must be 1..256)\n", threads);
        return 1;
    }

    double t0 = v_now();
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen"); return 1; }
    VHeader hdr;
    if (fread(&hdr, sizeof(hdr), 1, fp) != 1) { fprintf(stderr, "Bad header read\n"); return 1; }
    if (hdr.magic != EXPECTED_MAGIC || hdr.w < 2 || hdr.w > V_MAX_W ||
        hdr.N_closed == 0 || hdr.S <= 0 || hdr.gap < 0) {
        fprintf(stderr, "Invalid header magic/w/params\n"); return 1;
    }

    uint32_t N = hdr.N_closed;
    VKey *keys = (VKey *)malloc((size_t)N * sizeof(VKey));
    uint8_t *pi = (uint8_t *)malloc(N);
    int32_t *v = (int32_t *)malloc((size_t)N * sizeof(int32_t));
    if (!keys || !pi || !v) { fprintf(stderr, "OOM loading cert\n"); return 1; }
    if (fread(keys, sizeof(VKey), N, fp) != N ||
        fread(pi, 1, N, fp) != N ||
        fread(v, sizeof(int32_t), N, fp) != N) {
        fprintf(stderr, "Truncated cert file\n"); return 1;
    }
    if (fgetc(fp) != EOF) {
        fprintf(stderr, "Trailing bytes in cert file\n"); return 1;
    }
    fclose(fp);

    /* Independently build hash table and reject duplicates */
    uint64_t ht_cap = 1024;
    while (ht_cap < (uint64_t)N * 2ULL) ht_cap <<= 1;
    uint32_t *ht = (uint32_t *)malloc((size_t)ht_cap * sizeof(uint32_t));
    if (!ht) { fprintf(stderr, "OOM ht\n"); return 1; }
    memset(ht, 0xFF, (size_t)ht_cap * sizeof(uint32_t));
    uint64_t ht_mask = ht_cap - 1;
    for (uint32_t i = 0; i < N; i++) {
        uint64_t slot = v_hash(keys[i]) & ht_mask;
        while (ht[slot] != UINT32_MAX) {
            uint32_t id = ht[slot];
            if (keys[id].lo == keys[i].lo && keys[id].hi == keys[i].hi) {
                fprintf(stderr, "FAIL: Duplicate state key at indices %u and %u\n", id, i);
                return 1;
            }
            slot = (slot + 1) & ht_mask;
        }
        ht[slot] = i;
    }

    CheckResult res = run_check(hdr.w, hdr.Cmax, N, hdr.S, hdr.gap, keys, pi, v, ht, ht_mask,
                                UINT32_MAX, threads, neg_controls);
    if (!res.ok) {
        fprintf(stderr, "VERIFY FAIL: %s\n", res.fail_reason);
        return 1;
    }

    uint64_t g = gcd64((uint64_t)hdr.gap, (uint64_t)hdr.S);
    printf("VERIFY PASS [%s]: w=%d Cmax=%d K_bal=%d N=%u S=%lld gap=%lld rat=%llu/%llu UB_9dp=",
           path, hdr.w, hdr.Cmax, hdr.K_bal, N, (long long)hdr.S, (long long)hdr.gap,
           (unsigned long long)((uint64_t)hdr.gap / g),
           (unsigned long long)((uint64_t)hdr.S / g));
    print_ceil_dec(hdr.gap, hdr.S, 9);
    printf(" min_slack=%lld tight=%llu time=%.2fs\n",
           (long long)res.min_slack, (unsigned long long)res.tight_count, v_now() - t0);

    if (neg_controls) {
        int neg_pass = 0;

        /* Control 1: gap - 1 */
        CheckResult c1 = run_check(hdr.w, hdr.Cmax, N, hdr.S, hdr.gap - 1, keys, pi, v, ht, ht_mask, UINT32_MAX, threads, 0);
        printf("  NC1 (gap - 1): rejected=%s (%s)\n", !c1.ok ? "YES" : "NO", c1.ok ? "none" : c1.fail_reason);
        if (!c1.ok) neg_pass++;

        /* Control 2: lower potential on tight state -> rhs drops by 2 -> lhs > rhs */
        assert(res.found_tight_diff_child);
        uint32_t st = res.first_tight_idx;
        int32_t orig_vst = v[st];
        v[st] = orig_vst - 1;
        CheckResult c2 = run_check(hdr.w, hdr.Cmax, N, hdr.S, hdr.gap, keys, pi, v, ht, ht_mask, UINT32_MAX, threads, 0);
        v[st] = orig_vst;
        printf("  NC2 (v[tight] - 1 at %u): rejected=%s (%s)\n", st, !c2.ok ? "YES" : "NO", c2.ok ? "none" : c2.fail_reason);
        if (!c2.ok) neg_pass++;

        /* Control 3: raise potential on non-self child of tight state -> lhs rises by 1 -> lhs > rhs */
        uint32_t ch = res.first_tight_diff_child;
        int32_t orig_vch = v[ch];
        v[ch] = orig_vch + 1;
        CheckResult c3 = run_check(hdr.w, hdr.Cmax, N, hdr.S, hdr.gap, keys, pi, v, ht, ht_mask, UINT32_MAX, threads, 0);
        v[ch] = orig_vch;
        printf("  NC3 (v[child_of_tight] + 1 at %u): rejected=%s (%s)\n", ch, !c3.ok ? "YES" : "NO", c3.ok ? "none" : c3.fail_reason);
        if (!c3.ok) neg_pass++;

        /* Control 4: flip pi[s] on state where opposite action breaks Bellman or closure */
        assert(res.found_flip_bad);
        uint32_t fb = res.flip_bad_idx;
        pi[fb] = 1U - pi[fb];
        CheckResult c4 = run_check(hdr.w, hdr.Cmax, N, hdr.S, hdr.gap, keys, pi, v, ht, ht_mask, UINT32_MAX, threads, 0);
        pi[fb] = 1U - pi[fb];
        printf("  NC4 (flip pi[%u]): rejected=%s (%s)\n", fb, !c4.ok ? "YES" : "NO", c4.ok ? "none" : c4.fail_reason);
        if (!c4.ok) neg_pass++;

        /* Control 5: drop reachable state (child of tight state) -> closure failure */
        CheckResult c5 = run_check(hdr.w, hdr.Cmax, N, hdr.S, hdr.gap, keys, pi, v, ht, ht_mask, ch, threads, 0);
        printf("  NC5 (drop reachable state %u): rejected=%s (%s)\n", ch, !c5.ok ? "YES" : "NO", c5.ok ? "none" : c5.fail_reason);
        if (!c5.ok) neg_pass++;

        /* Control 6: corrupt s_empty key (when s_empty is index 0, flip its key) */
        int R0[V_MAX_W + 1], C0[V_MAX_W + 1];
        R0[0] = 0; C0[0] = 0;
        for (int k = 1; k <= hdr.w; k++) { R0[k] = V_INF; C0[k] = V_INF; }
        VKey ek = v_canon(R0, C0, 0, 0, hdr.w);
        uint32_t eid = ht_lookup(keys, ht, ht_mask, ek);
        assert(eid != UINT32_MAX);
        CheckResult c6 = run_check(hdr.w, hdr.Cmax, N, hdr.S, hdr.gap, keys, pi, v, ht, ht_mask, eid, threads, 0);
        printf("  NC6 (corrupt/drop s_empty at %u): rejected=%s (%s)\n", eid, !c6.ok ? "YES" : "NO", c6.ok ? "none" : c6.fail_reason);
        if (!c6.ok) neg_pass++;

        printf("Negative controls passed: %d/6\n", neg_pass);
        if (neg_pass != 6) return 1;
    }

    free(keys); free(pi); free(v); free(ht);
    return 0;
}
