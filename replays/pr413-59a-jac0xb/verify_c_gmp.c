/*
 * verify_c_gmp.c -- independent C99 + GMP exact verifier (clean room, no floats).
 *
 * Different algorithm from verify_stdlib.py:
 *   Herglotz:  H = P * (1/Q)            (series of 1/Q first, then 4-term convolution with P)
 *   Schur:     f_S = 1 - 2 P * (1/(SQ+P)) (series of 1/E first, E = SQ+P)
 * Both use Gaussian integers (mpz pairs) with denominators X0^(n+1), X0 = constant term.
 *
 * Bohr sum lower/upper bounds at r = p/q with scale M:
 *   term x = |c~|^2 p^(2n) M^2 / (|X0|^(2(n+1)) q^(2n)) ;  lb = isqrt(floor x), ub = ceil(sqrt(ceil x)).
 *
 * usage: verify_c_gmp herglotz L T N p q M_exp
 *        verify_c_gmp schur    L T S N p q M_exp
 *        verify_c_gmp all      (runs the four PR #413 cases)
 * build: cc -std=c99 -O2 -I/opt/homebrew/include verify_c_gmp.c -L/opt/homebrew/lib -lgmp -o verify_c_gmp
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

typedef struct { mpz_t re, im; } gz;

static void gz_init(gz *a) { mpz_init(a->re); mpz_init(a->im); }
static void gz_clear(gz *a) { mpz_clear(a->re); mpz_clear(a->im); }
static void gz_zero(gz *r) { mpz_set_ui(r->re, 0); mpz_set_ui(r->im, 0); }
/* r = a*b (r may alias) */
static void gz_mul(gz *r, const gz *a, const gz *b) {
    mpz_t t1, t2, t3, t4;
    mpz_inits(t1, t2, t3, t4, NULL);
    mpz_mul(t1, a->re, b->re); mpz_mul(t2, a->im, b->im);
    mpz_mul(t3, a->re, b->im); mpz_mul(t4, a->im, b->re);
    mpz_sub(r->re, t1, t2); mpz_add(r->im, t3, t4);
    mpz_clears(t1, t2, t3, t4, NULL);
}
static void gz_add(gz *r, const gz *a, const gz *b) { mpz_add(r->re, a->re, b->re); mpz_add(r->im, a->im, b->im); }
static void gz_norm2(mpz_t r, const gz *a) {
    mpz_t t; mpz_init(t);
    mpz_mul(r, a->re, a->re); mpz_mul(t, a->im, a->im); mpz_add(r, r, t);
    mpz_clear(t);
}
static void gz_scal(gz *r, const gz *a, const mpz_t s) { mpz_mul(r->re, a->re, s); mpz_mul(r->im, a->im, s); }

#define IDX(j, k, N) ((j) * ((N) + 1) + (k))

/* X = poly of bidegree (1,1) with coefficients X[0]=00, X[1]=10, X[2]=01, X[3]=11.
 * Computes c_jk = (1/X)_jk * X0^(n+1) for j+k<=N (Gaussian integers):
 *   c_00 = 1;  c_jk = -(X10 c_{j-1,k} + X01 c_{j,k-1} + X11 X0 c_{j-1,k-1}). */
static gz *inverse_series(gz X[4], int N) {
    int sz = (N + 1) * (N + 1);
    gz *c = malloc(sizeof(gz) * sz);
    for (int i = 0; i < sz; i++) gz_init(&c[i]);
    gz t, acc, X11X0; gz_init(&t); gz_init(&acc); gz_init(&X11X0);
    gz_mul(&X11X0, &X[3], &X[0]);
    mpz_set_ui(c[IDX(0, 0, N)].re, 1);
    for (int n = 1; n <= N; n++)
        for (int j = 0; j <= n; j++) {
            int k = n - j;
            gz_zero(&acc);
            if (j >= 1) { gz_mul(&t, &X[1], &c[IDX(j - 1, k, N)]); gz_add(&acc, &acc, &t); }
            if (k >= 1) { gz_mul(&t, &X[2], &c[IDX(j, k - 1, N)]); gz_add(&acc, &acc, &t); }
            if (j >= 1 && k >= 1) { gz_mul(&t, &X11X0, &c[IDX(j - 1, k - 1, N)]); gz_add(&acc, &acc, &t); }
            mpz_neg(c[IDX(j, k, N)].re, acc.re); mpz_neg(c[IDX(j, k, N)].im, acc.im);
        }
    gz_clear(&t); gz_clear(&acc); gz_clear(&X11X0);
    return c;
}

/* out_jk = (Pp * (1/X))_jk * X0^(n+1) = P00 c_jk + X0 (P10 c_{j-1,k} + P01 c_{j,k-1}) + X0^2 P11 c_{j-1,k-1} */
static gz *convolve(gz Pp[4], gz X0, gz *c, int N) {
    int sz = (N + 1) * (N + 1);
    gz *o = malloc(sizeof(gz) * sz);
    for (int i = 0; i < sz; i++) gz_init(&o[i]);
    gz t, X0sq, P10X0, P01X0, P11X0sq;
    gz_init(&t); gz_init(&X0sq); gz_init(&P10X0); gz_init(&P01X0); gz_init(&P11X0sq);
    gz_mul(&X0sq, &X0, &X0);
    gz_mul(&P10X0, &Pp[1], &X0); gz_mul(&P01X0, &Pp[2], &X0); gz_mul(&P11X0sq, &Pp[3], &X0sq);
    for (int n = 0; n <= N; n++)
        for (int j = 0; j <= n; j++) {
            int k = n - j;
            gz *r = &o[IDX(j, k, N)];
            gz_mul(r, &Pp[0], &c[IDX(j, k, N)]);
            if (j >= 1) { gz_mul(&t, &P10X0, &c[IDX(j - 1, k, N)]); gz_add(r, r, &t); }
            if (k >= 1) { gz_mul(&t, &P01X0, &c[IDX(j, k - 1, N)]); gz_add(r, r, &t); }
            if (j >= 1 && k >= 1) { gz_mul(&t, &P11X0sq, &c[IDX(j - 1, k - 1, N)]); gz_add(r, r, &t); }
        }
    gz_clear(&t); gz_clear(&X0sq); gz_clear(&P10X0); gz_clear(&P01X0); gz_clear(&P11X0sq);
    return o;
}

static void free_series(gz *a, int N) {
    for (int i = 0; i < (N + 1) * (N + 1); i++) gz_clear(&a[i]);
    free(a);
}

/* sum bounds of |a_jk| / |X0|^(n+1) * r^n over nmin<=n<=N */
static void bohr_bounds(gz *a, gz X0, int N, int nmin, const mpz_t p, const mpz_t q, const mpz_t M,
                        mpz_t lb, mpz_t ub) {
    mpz_t B, A, num, den, X, fl, rem, s, M2, pp, qq, Bp;
    mpz_inits(B, A, num, den, X, fl, rem, s, M2, pp, qq, Bp, NULL);
    gz_norm2(B, &X0);
    mpz_mul(M2, M, M);
    mpz_set_ui(lb, 0); mpz_set_ui(ub, 0);
    for (int n = 0; n <= N; n++) {
        mpz_pow_ui(pp, p, 2 * n); mpz_pow_ui(qq, q, 2 * n); mpz_pow_ui(Bp, B, n + 1);
        mpz_mul(num, pp, M2); mpz_mul(den, Bp, qq);
        if (n < nmin) continue;
        for (int j = 0; j <= n; j++) {
            gz_norm2(A, &a[IDX(j, n - j, N)]);
            mpz_mul(X, A, num);
            mpz_fdiv_qr(fl, rem, X, den);
            mpz_sqrt(s, fl);
            mpz_add(lb, lb, s);
            if (mpz_sgn(rem) != 0) mpz_add_ui(fl, fl, 1);  /* ceil */
            mpz_sqrtrem(s, rem, fl);
            if (mpz_sgn(rem) != 0) mpz_add_ui(s, s, 1);
            mpz_add(ub, ub, s);
        }
    }
    mpz_clears(B, A, num, den, X, fl, rem, s, M2, pp, qq, Bp, NULL);
}

/* P = L U + i T V, Q = L V + i T U, U = 1+z-w-zw, V = 1+zw */
static void build_PQ(const mpz_t L, const mpz_t T, gz P[4], gz Q[4]) {
    static const int U[4] = {1, 1, -1, -1};
    static const int V[4] = {1, 0, 0, 1};
    for (int i = 0; i < 4; i++) {
        mpz_mul_si(P[i].re, L, U[i]); mpz_mul_si(P[i].im, T, V[i]);
        mpz_mul_si(Q[i].re, L, V[i]); mpz_mul_si(Q[i].im, T, U[i]);
    }
}

static void print_bounds(const char *tag, mpz_t lb, mpz_t ub, mpz_t M) {
    mpz_t d; mpz_init(d);
    gmp_printf("%s SUM_LB=%Zd\n", tag, lb);
    gmp_printf("%s SUM_UB=%Zd\n", tag, ub);
    mpz_sub(d, lb, M);
    gmp_printf("%s MARGIN_LB_NUM=%Zd (over M)\n", tag, d);
    printf("%s VERDICT=%s\n", tag, mpz_cmp(lb, M) > 0 ? "PASS(sum>1)" : (mpz_cmp(ub, M) < 0 ? "FAIL(sum<1)" : "UNDECIDED"));
    mpz_clear(d);
}

static int run_herglotz(const char *Ls, const char *Ts, int N, const char *ps, const char *qs, int Mexp) {
    mpz_t L, T, p, q, M, lb, ub;
    mpz_inits(L, T, p, q, M, lb, ub, NULL);
    mpz_set_str(L, Ls, 10); mpz_set_str(T, Ts, 10); mpz_set_str(p, ps, 10); mpz_set_str(q, qs, 10);
    mpz_ui_pow_ui(M, 10, Mexp);
    gz P[4], Q[4];
    for (int i = 0; i < 4; i++) { gz_init(&P[i]); gz_init(&Q[i]); }
    build_PQ(L, T, P, Q);
    gz *c = inverse_series(Q, N);
    gz *h = convolve(P, Q[0], c, N);
    /* h00 check: h~00 = P00 * 1 must equal Q00 (h00 = 1) */
    int h00 = mpz_cmp(h[0].re, Q[0].re) == 0 && mpz_cmp(h[0].im, Q[0].im) == 0;
    bohr_bounds(h, Q[0], N, 1, p, q, M, lb, ub);
    char tag[128];
    snprintf(tag, sizeof tag, "[C herglotz L=%s T=%s N=%d]", Ls, Ts, N);
    printf("%s h00==1: %s\n", tag, h00 ? "true" : "false");
    print_bounds(tag, lb, ub, M);
    int ok = h00 && mpz_cmp(lb, M) > 0;
    free_series(c, N); free_series(h, N);
    for (int i = 0; i < 4; i++) { gz_clear(&P[i]); gz_clear(&Q[i]); }
    mpz_clears(L, T, p, q, M, lb, ub, NULL);
    return ok;
}

static int run_schur(const char *Ls, const char *Ts, const char *Ss, int N, const char *ps, const char *qs, int Mexp) {
    mpz_t L, T, S, p, q, M, lb, ub, two;
    mpz_inits(L, T, S, p, q, M, lb, ub, two, NULL);
    mpz_set_str(L, Ls, 10); mpz_set_str(T, Ts, 10); mpz_set_str(S, Ss, 10);
    mpz_set_str(p, ps, 10); mpz_set_str(q, qs, 10);
    mpz_ui_pow_ui(M, 10, Mexp);
    mpz_set_ui(two, 2);
    gz P[4], Q[4], E[4], t;
    gz_init(&t);
    for (int i = 0; i < 4; i++) { gz_init(&P[i]); gz_init(&Q[i]); gz_init(&E[i]); }
    build_PQ(L, T, P, Q);
    for (int i = 0; i < 4; i++) { gz_scal(&t, &Q[i], S); gz_add(&E[i], &t, &P[i]); }
    gz *c = inverse_series(E, N);
    gz *psi = convolve(P, E[0], c, N);   /* psi~ = (P/E)_jk * E0^(n+1) */
    /* f~_jk = delta_{jk,00} E0 - 2 psi~_jk */
    int sz = (N + 1) * (N + 1);
    for (int i = 0; i < sz; i++) { mpz_mul(psi[i].re, psi[i].re, two); mpz_mul(psi[i].im, psi[i].im, two);
                                   mpz_neg(psi[i].re, psi[i].re); mpz_neg(psi[i].im, psi[i].im); }
    gz_add(&psi[0], &psi[0], &E[0]);
    bohr_bounds(psi, E[0], N, 0, p, q, M, lb, ub);
    char tag[160];
    snprintf(tag, sizeof tag, "[C schur L=%s T=%s S=%s N=%d]", Ls, Ts, Ss, N);
    print_bounds(tag, lb, ub, M);
    int ok = mpz_sgn(S) > 0 && mpz_cmp(lb, M) > 0;
    free_series(c, N); free_series(psi, N);
    gz_clear(&t);
    for (int i = 0; i < 4; i++) { gz_clear(&P[i]); gz_clear(&Q[i]); gz_clear(&E[i]); }
    mpz_clears(L, T, S, p, q, M, lb, ub, two, NULL);
    return ok;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "herglotz") == 0 && argc == 8)
        return run_herglotz(argv[2], argv[3], atoi(argv[4]), argv[5], argv[6], atoi(argv[7])) ? 0 : 1;
    if (argc >= 2 && strcmp(argv[1], "schur") == 0 && argc == 9)
        return run_schur(argv[2], argv[3], argv[4], atoi(argv[5]), argv[6], argv[7], atoi(argv[8])) ? 0 : 1;
    if (argc == 1 || (argc == 2 && strcmp(argv[1], "all") == 0)) {
        int ok = 1;
        ok &= run_herglotz("1000000000000", "1226959270039", 56, "302825279490987594822", "1000000000000000000000", 60);
        ok &= run_herglotz("1000000000", "1226959270", 44, "3028252794909876", "10000000000000000", 60);
        ok &= run_schur("1000000000000", "1226959270039", "10000000000000000000000000", 56,
                        "302825279490987594822", "1000000000000000000000", 100);
        ok &= run_schur("1000000000", "1226959270", "100000000000000000000", 44,
                        "3028252794909876", "10000000000000000", 100);
        printf("VERDICT verify_c_gmp: %s\n", ok ? "ALL CHECKS PASS" : "SOME CHECK FAILED");
        return ok ? 0 : 1;
    }
    fprintf(stderr, "usage: see header\n");
    return 2;
}
