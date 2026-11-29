/*
 * verify_c_ntt.c -- clean-room exact verifier #2 for the C_{1d} upper-bound
 * certificate of PR #411.  Standalone C99 (+ unsigned __int128), zlib for gzip,
 * GMP for the final big-integer arithmetic.  Shares no code with
 * verify_kronecker.py.
 *
 * Mathematics: f = sum_i v_i 1[-1/4 + i h, -1/4 + (i+1) h), h = 1/(2N).
 * f*f is piecewise linear with knots at -1/2 + k h; at knot -1/2 + (m+1) h its
 * value is h * c_m, c_m = sum_{i+j=m} v_i v_j, and it vanishes at +-1/2.
 * Hence C(f) = sup|f*f| / (int f)^2 = 2N max_m |c_m| / S^2,  S = sum v_i.
 *
 * Algorithm: the full autoconvolution c is computed by 4 independent
 * number-theoretic transforms modulo four ~2^62 primes p = k 2^23 + 1 (found
 * and Miller-Rabin certified at start-up), combined with Garner's mixed-radix
 * CRT into exact signed integers (|c_m| < N max|v|^2 < P/2 is checked).
 * The deciding knot is re-derived by an independent direct O(N) sum.
 *
 * Build: cc -O3 -std=c99 -o verify_c_ntt verify_c_ntt.c -I/opt/homebrew/include \
 *        -L/opt/homebrew/lib -lgmp -lz
 * Usage: verify_c_ntt CERT [--expect-sha256 HEX] [--bound-num INT --bound-den INT]
 * Exit status 0 = ACCEPT, 1 = REJECT, 2 = usage error.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <zlib.h>
#include <gmp.h>

typedef uint64_t u64;
typedef int64_t i64;
typedef unsigned __int128 u128;
typedef __int128 i128;

/* ------------------------------------------------------------------ output */
static void outs(const char *k, const char *v) { printf("%s=%s\n", k, v); fflush(stdout); }
static void outz(const char *k, const mpz_t z) { char *s = mpz_get_str(NULL, 10, z); outs(k, s); free(s); }
static void outl(const char *k, long long x) { printf("%s=%lld\n", k, x); fflush(stdout); }

static void reject(const char *reason) {
    outs("REJECT_REASON", reason);
    outs("VERDICT", "REJECT");
    exit(1);
}

static double now_s(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* ------------------------------------------------------------------ SHA-256 */
typedef struct { uint32_t h[8]; uint64_t len; unsigned char buf[64]; size_t nbuf; } sha256_ctx;
static const uint32_t K256[64] = {
 0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
 0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
 0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
 0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
 0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
 0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
 0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
 0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
#define ROR(x,n) (((x) >> (n)) | ((x) << (32 - (n))))
static void sha256_block(sha256_ctx *c, const unsigned char *p) {
    uint32_t w[64], a, b, cc, d, e, f, g, h;
    for (int i = 0; i < 16; i++)
        w[i] = ((uint32_t)p[4*i] << 24) | ((uint32_t)p[4*i+1] << 16) | ((uint32_t)p[4*i+2] << 8) | p[4*i+3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = ROR(w[i-15], 7) ^ ROR(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = ROR(w[i-2], 17) ^ ROR(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    a = c->h[0]; b = c->h[1]; cc = c->h[2]; d = c->h[3]; e = c->h[4]; f = c->h[5]; g = c->h[6]; h = c->h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = ROR(e, 6) ^ ROR(e, 11) ^ ROR(e, 25);
        uint32_t ch = (e & f) ^ (~e & g);
        uint32_t t1 = h + S1 + ch + K256[i] + w[i];
        uint32_t S0 = ROR(a, 2) ^ ROR(a, 13) ^ ROR(a, 22);
        uint32_t mj = (a & b) ^ (a & cc) ^ (b & cc);
        uint32_t t2 = S0 + mj;
        h = g; g = f; f = e; e = d + t1; d = cc; cc = b; b = a; a = t1 + t2;
    }
    c->h[0] += a; c->h[1] += b; c->h[2] += cc; c->h[3] += d; c->h[4] += e; c->h[5] += f; c->h[6] += g; c->h[7] += h;
}
static void sha256_init(sha256_ctx *c) {
    static const uint32_t iv[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    memcpy(c->h, iv, sizeof iv); c->len = 0; c->nbuf = 0;
}
static void sha256_update(sha256_ctx *c, const void *data, size_t n) {
    const unsigned char *p = data; c->len += n;
    while (n) {
        size_t take = 64 - c->nbuf; if (take > n) take = n;
        memcpy(c->buf + c->nbuf, p, take); c->nbuf += take; p += take; n -= take;
        if (c->nbuf == 64) { sha256_block(c, c->buf); c->nbuf = 0; }
    }
}
static void sha256_final_hex(sha256_ctx *c, char hex[65]) {
    uint64_t bits = c->len * 8; unsigned char pad = 0x80, z = 0, lb[8];
    sha256_update(c, &pad, 1);
    while (c->nbuf != 56) sha256_update(c, &z, 1);
    for (int i = 0; i < 8; i++) lb[i] = (unsigned char)(bits >> (56 - 8*i));
    sha256_update(c, lb, 8);
    for (int i = 0; i < 8; i++) sprintf(hex + 8*i, "%08x", c->h[i]);
    hex[64] = 0;
}

/* ------------------------------------------------------------------ modular arithmetic */
static inline u64 mulm(u64 a, u64 b, u64 p) { return (u64)(((u128)a * b) % p); }
static u64 powm(u64 a, u64 e, u64 p) { u64 r = 1 % p; a %= p; while (e) { if (e & 1) r = mulm(r, a, p); a = mulm(a, a, p); e >>= 1; } return r; }
static int miller_rabin(u64 n) {
    static const u64 bases[12] = {2,3,5,7,11,13,17,19,23,29,31,37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) { if (n == bases[i]) return 1; if (n % bases[i] == 0) return 0; }
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {              /* deterministic for n < 3.3e24 */
        u64 x = powm(bases[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) { x = mulm(x, x, n); if (x == n - 1) { comp = 0; break; } }
        if (comp) return 0;
    }
    return 1;
}
/* smallest generator of (Z/pZ)^* for p = k 2^e + 1 */
static u64 primitive_root(u64 p) {
    u64 fac[64]; int nf = 0; u64 m = p - 1;
    if (!(m & 1)) { fac[nf++] = 2; while (!(m & 1)) m >>= 1; }
    for (u64 q = 3; q * q <= m; q += 2) if (m % q == 0) { fac[nf++] = q; while (m % q == 0) m /= q; }
    if (m > 1) fac[nf++] = m;
    for (u64 g = 2;; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) if (powm(g, (p - 1) / fac[i], p) == 1) { ok = 0; break; }
        if (ok) return g;
    }
}

static void ntt(u64 *a, size_t L, u64 p, u64 w /* primitive L-th root */) {
    for (size_t i = 1, j = 0; i < L; i++) {
        size_t bit = L >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) { u64 t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    u64 *tw = malloc(sizeof(u64) * (L / 2 + 1));
    for (size_t len = 2; len <= L; len <<= 1) {
        u64 wl = powm(w, L / len, p);
        size_t half = len / 2;
        tw[0] = 1;
        for (size_t k = 1; k < half; k++) tw[k] = mulm(tw[k-1], wl, p);
        for (size_t i = 0; i < L; i += len)
            for (size_t k = 0; k < half; k++) {
                u64 u = a[i+k], v = mulm(a[i+k+half], tw[k], p);
                u64 s = u + v; if (s >= p) s -= p;
                a[i+k] = s;
                a[i+k+half] = (u >= v) ? u - v : u + p - v;
            }
    }
    free(tw);
}

/* ------------------------------------------------------------------ minimal JSON */
typedef struct { const char *s; size_t n, i; } jcur;
static void jws(jcur *c) { while (c->i < c->n && (c->s[c->i]==' '||c->s[c->i]=='\n'||c->s[c->i]=='\r'||c->s[c->i]=='\t')) c->i++; }
static int jpeek(jcur *c) { jws(c); return c->i < c->n ? (unsigned char)c->s[c->i] : -1; }
static void jexpect(jcur *c, char ch, const char *what) {
    if (jpeek(c) != ch) { char m[200]; snprintf(m, sizeof m, "JSON parse failed: expected '%c' %s at byte %zu", ch, what, c->i); reject(m); }
    c->i++;
}
/* returns malloc'd raw string contents (escapes kept verbatim) */
static char *jstring(jcur *c) {
    jexpect(c, '"', "(string)");
    size_t st = c->i;
    while (c->i < c->n && c->s[c->i] != '"') {
        if ((unsigned char)c->s[c->i] < 0x20) reject("JSON parse failed: control character in string");
        if (c->s[c->i] == '\\') c->i++;
        c->i++;
    }
    if (c->i >= c->n) reject("JSON parse failed: unterminated string");
    size_t len = c->i - st; c->i++;
    char *r = malloc(len + 1); memcpy(r, c->s + st, len); r[len] = 0; return r;
}
/* scans a JSON number token; returns 1 if it is an integer, 0 if it has frac/exp. Sets [*b,*e). */
static int jnumber(jcur *c, size_t *b, size_t *e) {
    jws(c); size_t st = c->i;
    if (c->i < c->n && c->s[c->i] == '-') c->i++;
    if (c->i >= c->n || c->s[c->i] < '0' || c->s[c->i] > '9') reject("JSON parse failed: bad number");
    if (c->s[c->i] == '0') { c->i++; if (c->i < c->n && c->s[c->i] >= '0' && c->s[c->i] <= '9') reject("JSON parse failed: leading zero"); }
    else while (c->i < c->n && c->s[c->i] >= '0' && c->s[c->i] <= '9') c->i++;
    int isint = 1;
    if (c->i < c->n && c->s[c->i] == '.') {
        isint = 0; c->i++;
        if (c->i >= c->n || c->s[c->i] < '0' || c->s[c->i] > '9') reject("JSON parse failed: bad fraction");
        while (c->i < c->n && c->s[c->i] >= '0' && c->s[c->i] <= '9') c->i++;
    }
    if (c->i < c->n && (c->s[c->i] == 'e' || c->s[c->i] == 'E')) {
        isint = 0; c->i++;
        if (c->i < c->n && (c->s[c->i] == '+' || c->s[c->i] == '-')) c->i++;
        if (c->i >= c->n || c->s[c->i] < '0' || c->s[c->i] > '9') reject("JSON parse failed: bad exponent");
        while (c->i < c->n && c->s[c->i] >= '0' && c->s[c->i] <= '9') c->i++;
    }
    *b = st; *e = c->i; return isint;
}
static void jskip(jcur *c, int depth) {
    if (depth > 64) reject("JSON parse failed: nesting too deep");
    int ch = jpeek(c);
    if (ch == '"') { free(jstring(c)); return; }
    if (ch == '{') {
        c->i++; if (jpeek(c) == '}') { c->i++; return; }
        for (;;) { free(jstring(c)); jexpect(c, ':', "after key"); jskip(c, depth+1);
                   if (jpeek(c) == ',') { c->i++; continue; } jexpect(c, '}', "closing object"); return; }
    }
    if (ch == '[') {
        c->i++; if (jpeek(c) == ']') { c->i++; return; }
        for (;;) { jskip(c, depth+1); if (jpeek(c) == ',') { c->i++; continue; } jexpect(c, ']', "closing array"); return; }
    }
    if (ch == '-' || (ch >= '0' && ch <= '9')) { size_t b, e; jnumber(c, &b, &e); return; }
    if (c->n - c->i >= 4 && !strncmp(c->s + c->i, "true", 4)) { c->i += 4; return; }
    if (c->n - c->i >= 5 && !strncmp(c->s + c->i, "false", 5)) { c->i += 5; return; }
    if (c->n - c->i >= 4 && !strncmp(c->s + c->i, "null", 4)) { c->i += 4; return; }
    reject("JSON parse failed: unexpected token");
}
static const char *jtypename(jcur *c) {
    int ch = jpeek(c);
    if (ch == '"') return "string"; if (ch == '{') return "object"; if (ch == '[') return "list";
    if (ch == 't' || ch == 'f') return "bool"; if (ch == 'n') return "null";
    return "unknown";
}

/* declared integer metadata: kept as decimal text; NULL text with present=1 means "not an integer" */
typedef struct { const char *key; int present; char *text; } meta_t;

/* ------------------------------------------------------------------ main */
int main(int argc, char **argv) {
    const char *cert = NULL, *expect_sha = NULL, *bnum_s = "1451305475292589", *bden_s = "1000000000000000";
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--expect-sha256") && i + 1 < argc) expect_sha = argv[++i];
        else if (!strcmp(argv[i], "--bound-num") && i + 1 < argc) bnum_s = argv[++i];
        else if (!strcmp(argv[i], "--bound-den") && i + 1 < argc) bden_s = argv[++i];
        else if (!cert) cert = argv[i];
        else { fprintf(stderr, "usage error\n"); return 2; }
    }
    if (!cert) { fprintf(stderr, "usage: verify_c_ntt CERT [--expect-sha256 HEX] [--bound-num N --bound-den D]\n"); return 2; }
    mpz_t bnum, bden;
    if (mpz_init_set_str(bnum, bnum_s, 10) || mpz_init_set_str(bden, bden_s, 10) || mpz_sgn(bden) <= 0) { fprintf(stderr, "bad bound\n"); return 2; }
    double t_start = now_s();
    printf("IMPL=verify_c_ntt.c (C99, 4-prime NTT + Garner CRT, GMP %s)\n", gmp_version);

    /* ---- read file */
    FILE *fp = fopen(cert, "rb");
    if (!fp) reject("cannot read certificate");
    fseek(fp, 0, SEEK_END); long fsz = ftell(fp); fseek(fp, 0, SEEK_SET);
    if (fsz < 0) reject("cannot size certificate");
    unsigned char *raw = malloc((size_t)fsz + 1);
    if (fread(raw, 1, (size_t)fsz, fp) != (size_t)fsz) reject("short read");
    fclose(fp);
    sha256_ctx sc; char hex[65];
    sha256_init(&sc); sha256_update(&sc, raw, (size_t)fsz); sha256_final_hex(&sc, hex);
    outs("FILE_SHA256", hex);
    if (expect_sha) {
        char lower[80]; size_t k = 0;
        for (; expect_sha[k] && k < 79; k++) lower[k] = (expect_sha[k] >= 'A' && expect_sha[k] <= 'F') ? expect_sha[k] + 32 : expect_sha[k];
        lower[k] = 0;
        if (strcmp(lower, hex)) { char m[256]; snprintf(m, sizeof m, "SHA-256 mismatch: expected %s, got %s", lower, hex); reject(m); }
        outs("SHA256_MATCH", "TRUE");
    }

    /* ---- gunzip if needed */
    char *js; size_t jn;
    if (fsz >= 2 && raw[0] == 0x1f && raw[1] == 0x8b) {
        z_stream zs; memset(&zs, 0, sizeof zs);
        if (inflateInit2(&zs, 16 + MAX_WBITS) != Z_OK) reject("gzip decode failed: init");
        size_t cap = (size_t)fsz * 4 + 1024, used = 0;
        js = malloc(cap);
        zs.next_in = raw; zs.avail_in = (uInt)fsz;
        int rc;
        for (;;) {
            if (cap - used < 1 << 20) { cap *= 2; js = realloc(js, cap); }
            zs.next_out = (Bytef *)js + used; zs.avail_out = (uInt)(cap - used - 1);
            rc = inflate(&zs, Z_NO_FLUSH);
            used = cap - 1 - zs.avail_out;
            if (rc == Z_STREAM_END) break;
            if (rc != Z_OK) { char m[128]; snprintf(m, sizeof m, "gzip decode failed: zlib rc=%d (%s)", rc, zs.msg ? zs.msg : "truncated/corrupt"); reject(m); }
            if (zs.avail_in == 0 && zs.avail_out != 0) reject("gzip decode failed: truncated stream (no end-of-stream marker)");
        }
        if (zs.avail_in != 0) reject("gzip decode failed: trailing data after gzip member");
        inflateEnd(&zs);
        jn = used; js[jn] = 0;
    } else { js = (char *)raw; jn = (size_t)fsz; raw = NULL; }
    free(raw);

    /* ---- parse JSON object */
    jcur c = { js, jn, 0 };
    if (jpeek(&c) != '{') reject("top-level JSON is not an object");
    c.i++;
    i64 *v = NULL; size_t nv = 0, vcap = 0; int have_v = 0;
    meta_t meta[5] = { {"n",0,NULL}, {"max_abs_v",0,NULL}, {"sum_v",0,NULL}, {"score_num",0,NULL}, {"score_den",0,NULL} };
    char *claim = NULL; int have_claim = 0, claim_not_string = 0;
    char *seen[256]; int nseen = 0;
    const i64 LIM = (i64)1 << 62;
    if (jpeek(&c) != '}') for (;;) {
        char *key = jstring(&c);
        for (int s = 0; s < nseen; s++) if (!strcmp(seen[s], key)) { char m[160]; snprintf(m, sizeof m, "duplicate JSON key '%s'", key); reject(m); }
        if (nseen < 256) seen[nseen++] = key;
        jexpect(&c, ':', "after key");
        if (!strcmp(key, "v_int")) {
            if (jpeek(&c) != '[') reject("missing or non-list v_int");
            c.i++; have_v = 1;
            if (jpeek(&c) != ']') for (;;) {
                int ch = jpeek(&c);
                if (!(ch == '-' || (ch >= '0' && ch <= '9'))) {
                    char m[160]; snprintf(m, sizeof m, "v_int[%zu] is not an integer (got %s)", nv, jtypename(&c)); reject(m);
                }
                size_t b, e;
                if (!jnumber(&c, &b, &e)) { char m[160]; snprintf(m, sizeof m, "v_int[%zu] is not an integer (got float: %.*s)", nv, (int)(e - b), js + b); reject(m); }
                /* exact int64 parse with |x| < 2^62 */
                int neg = js[b] == '-'; size_t p = b + neg; u128 acc = 0;
                for (; p < e; p++) { acc = acc * 10 + (u64)(js[p] - '0'); if (acc >= (u128)LIM) { char m[160]; snprintf(m, sizeof m, "v_int[%zu] magnitude >= 2^62 unsupported", nv); reject(m); } }
                if (nv == vcap) { vcap = vcap ? vcap * 2 : 1 << 20; v = realloc(v, vcap * sizeof(i64)); }
                v[nv++] = neg ? -(i64)acc : (i64)acc;
                if (jpeek(&c) == ',') { c.i++; continue; }
                jexpect(&c, ']', "closing v_int");
                break;
            } else c.i++;
        } else if (!strcmp(key, "claim")) {
            have_claim = 1;
            if (jpeek(&c) == '"') claim = jstring(&c); else { claim_not_string = 1; jskip(&c, 0); }
        } else {
            int mi = -1;
            for (int k = 0; k < 5; k++) if (!strcmp(key, meta[k].key)) mi = k;
            if (mi >= 0) {
                meta[mi].present = 1;
                int ch = jpeek(&c);
                if (ch == '-' || (ch >= '0' && ch <= '9')) {
                    size_t b, e;
                    if (jnumber(&c, &b, &e)) { meta[mi].text = malloc(e - b + 1); memcpy(meta[mi].text, js + b, e - b); meta[mi].text[e - b] = 0; }
                } else jskip(&c, 0);
            } else jskip(&c, 0);
        }
        if (jpeek(&c) == ',') { c.i++; continue; }
        jexpect(&c, '}', "closing top-level object");
        break;
    } else c.i++;
    if (jpeek(&c) != -1) reject("JSON parse failed: trailing data");
    if (!have_v) reject("missing or non-list v_int");
    if (!meta[0].present || !meta[0].text) reject("missing or non-integer field n");
    {
        mpz_t dn; mpz_init_set_str(dn, meta[0].text, 10);
        if (mpz_cmp_ui(dn, nv) != 0 || mpz_sgn(dn) < 0) {
            char m[200]; snprintf(m, sizeof m, "length mismatch: declared n=%s but len(v_int)=%zu", meta[0].text, nv); reject(m);
        }
        mpz_clear(dn);
    }
    if (nv < 1) reject("empty height vector");
    const size_t N = nv;
    i128 S128 = 0; u64 maxv = 0;
    for (size_t i = 0; i < N; i++) { S128 += v[i]; u64 a = v[i] < 0 ? (u64)(-v[i]) : (u64)v[i]; if (a > maxv) maxv = a; }
    mpz_t S, Mv, tmp;
    mpz_inits(S, Mv, tmp, NULL);
    { u128 u = S128 < 0 ? (u128)(-S128) : (u128)S128;
      mpz_set_ui(S, (u64)(u >> 64)); mpz_mul_2exp(S, S, 64); mpz_add_ui(S, S, (u64)u); if (S128 < 0) mpz_neg(S, S); }
    mpz_set_ui(Mv, maxv);
    outl("N", (long long)N); outz("S", S); outz("MAX_ABS_V", Mv);
    if (mpz_sgn(S) == 0) reject("sum of heights is zero: int f = 0, ratio undefined");

    /* ---- NTT setup */
    const size_t Lc = 2 * N - 1;
    size_t L = 1; int lg = 0; while (L < Lc) { L <<= 1; lg++; }
    const int E = 23;
    if (lg > E) reject("N too large for this NTT configuration");
    u64 P[4]; int np = 0;
    for (u64 k = (((u64)1 << 62) - 1) >> E; np < 4 && k > 0; k--) { u64 p = (k << E) | 1; if (miller_rabin(p)) P[np++] = p; }
    mpz_t Pall, half, bound; mpz_inits(Pall, half, bound, NULL);
    mpz_set_ui(Pall, 1); for (int q = 0; q < 4; q++) mpz_mul_ui(Pall, Pall, P[q]);
    mpz_mul(bound, Mv, Mv); mpz_mul_ui(bound, bound, N); mpz_mul_2exp(bound, bound, 1);   /* 2 N max|v|^2 */
    if (mpz_cmp(bound, Pall) >= 0) reject("internal: CRT modulus too small");
    mpz_fdiv_q_2exp(half, Pall, 1);
    {
        char buf[64];
        for (int q = 0; q < 4; q++) { snprintf(buf, sizeof buf, "NTT_PRIME_%d", q); printf("%s=%llu\n", buf, (unsigned long long)P[q]); }
        outl("NTT_LENGTH", (long long)L);
    }
    double t_ntt = now_s();
    u64 *R[4];
    for (int q = 0; q < 4; q++) {
        u64 p = P[q], g = primitive_root(p);
        u64 w = powm(g, (p - 1) / L, p), winv = powm(w, p - 2, p), Linv = powm(L % p, p - 2, p);
        if (powm(w, L, p) != 1 || (L > 1 && powm(w, L / 2, p) == 1)) reject("internal: bad root of unity");
        u64 *a = calloc(L, sizeof(u64));
        for (size_t i = 0; i < N; i++) a[i] = v[i] >= 0 ? (u64)v[i] % p : (p - ((u64)(-v[i]) % p)) % p;
        ntt(a, L, p, w);
        for (size_t i = 0; i < L; i++) a[i] = mulm(a[i], a[i], p);
        ntt(a, L, p, winv);
        for (size_t i = 0; i < L; i++) a[i] = mulm(a[i], Linv, p);
        for (size_t i = Lc; i < L; i++) if (a[i] != 0) reject("internal: nonzero wrap-around coefficient");
        R[q] = a;
    }
    printf("NTT_SECONDS=%.2f\n", now_s() - t_ntt);

    /* ---- Garner CRT -> exact signed coefficients */
    u64 inv01 = powm(P[0] % P[1], P[1] - 2, P[1]);
    u64 p01_2 = mulm(P[0] % P[2], P[1] % P[2], P[2]), inv012 = powm(p01_2, P[2] - 2, P[2]);
    u64 p01_3 = mulm(P[0] % P[3], P[1] % P[3], P[3]), p012_3 = mulm(p01_3, P[2] % P[3], P[3]), inv0123 = powm(p012_3, P[3] - 2, P[3]);
    mpz_t *cz = malloc(sizeof(mpz_t) * Lc);
    for (size_t m = 0; m < Lc; m++) {
        u64 r0 = R[0][m], r1 = R[1][m], r2 = R[2][m], r3 = R[3][m];
        u64 a0 = r0;
        u64 a1 = mulm((r1 + P[1] - a0 % P[1]) % P[1], inv01, P[1]);
        u64 s2 = (a0 % P[2] + mulm(a1 % P[2], P[0] % P[2], P[2])) % P[2];
        u64 a2 = mulm((r2 + P[2] - s2) % P[2], inv012, P[2]);
        u64 s3 = (a0 % P[3] + mulm(a1 % P[3], P[0] % P[3], P[3])) % P[3];
        s3 = (s3 + mulm(a2 % P[3], p01_3, P[3])) % P[3];
        u64 a3 = mulm((r3 + P[3] - s3) % P[3], inv0123, P[3]);
        mpz_init_set_ui(cz[m], a3);
        mpz_mul_ui(cz[m], cz[m], P[2]); mpz_add_ui(cz[m], cz[m], a2);
        mpz_mul_ui(cz[m], cz[m], P[1]); mpz_add_ui(cz[m], cz[m], a1);
        mpz_mul_ui(cz[m], cz[m], P[0]); mpz_add_ui(cz[m], cz[m], a0);
        if (mpz_cmp(cz[m], half) > 0) mpz_sub(cz[m], cz[m], Pall);
    }
    for (int q = 0; q < 4; q++) free(R[q]);

    /* ---- sum_m c_m == S^2 */
    mpz_t sumc, S2; mpz_inits(sumc, S2, NULL);
    for (size_t m = 0; m < Lc; m++) mpz_add(sumc, sumc, cz[m]);
    mpz_mul(S2, S, S);
    if (mpz_cmp(sumc, S2) != 0) reject("internal: sum_m c_m != S^2");
    outs("SUM_C_EQUALS_S2", "TRUE");

    /* ---- extremes */
    mpz_t maxc, minc, M, absx; mpz_inits(maxc, minc, M, absx, NULL);
    mpz_set(maxc, cz[0]); mpz_set(minc, cz[0]);
    for (size_t m = 1; m < Lc; m++) { if (mpz_cmp(cz[m], maxc) > 0) mpz_set(maxc, cz[m]); if (mpz_cmp(cz[m], minc) < 0) mpz_set(minc, cz[m]); }
    mpz_neg(tmp, minc);
    if (mpz_cmp(maxc, tmp) >= 0) mpz_set(M, maxc); else mpz_set(M, tmp);
    size_t mstar = (size_t)-1, nargmax = 0;
    for (size_t m = 0; m < Lc; m++) if (mpz_cmpabs(cz[m], M) == 0) { if (mstar == (size_t)-1) mstar = m; nargmax++; }
    outz("MAX_C_SIGNED", maxc); outz("MIN_C_SIGNED", minc); outz("MAX_ABS_C", M);
    outl("DECIDING_KNOT_M", (long long)mstar); outz("DECIDING_KNOT_C", cz[mstar]);
    {
        long long tn = (long long)mstar + 1 - (long long)N, td = 2 * (long long)N;
        long long a = tn < 0 ? -tn : tn, b = td; while (b) { long long t = a % b; a = b; b = t; }
        if (a == 0) a = td;
        printf("DECIDING_KNOT_T=%lld/%lld\n", tn / a, td / a);
    }
    outl("ARGMAX_COUNT", (long long)nargmax);

    /* ---- independent direct deciding-knot sum: c_m = sum_i v_i v_{m-i} */
    {
        mpz_t direct, part; mpz_inits(direct, part, NULL);
        size_t lo = mstar >= N ? mstar - N + 1 : 0, hi = mstar < N ? mstar : N - 1;
        i128 acc = 0; int cnt = 0;
        for (size_t i = lo; i <= hi; i++) {
            acc += (i128)v[i] * (i128)v[mstar - i];
            if (++cnt == 4 || i == hi) {
                u128 u = acc < 0 ? (u128)(-acc) : (u128)acc;
                mpz_set_ui(part, (u64)(u >> 64)); mpz_mul_2exp(part, part, 64); mpz_add_ui(part, part, (u64)u);
                if (acc < 0) mpz_sub(direct, direct, part); else mpz_add(direct, direct, part);
                acc = 0; cnt = 0;
            }
        }
        if (mpz_cmp(direct, cz[mstar]) != 0) reject("internal: direct deciding-knot sum disagrees with NTT");
        outz("DIRECT_KNOT_SUM", direct); outs("DIRECT_KNOT_SUM_MATCH", "TRUE");
        mpz_clears(direct, part, NULL);
    }

    /* ---- exact score */
    mpz_t num, den, g, q, r, ten40; mpz_inits(num, den, g, q, r, ten40, NULL);
    mpz_mul_ui(num, M, 2 * (u64)N); mpz_set(den, S2);
    mpz_gcd(g, num, den); mpz_divexact(num, num, g); mpz_divexact(den, den, g);
    outz("SCORE_NUM", num); outz("SCORE_DEN", den);
    mpz_fdiv_qr(q, r, num, den); mpz_ui_pow_ui(ten40, 10, 40); mpz_mul(r, r, ten40); mpz_fdiv_q(r, r, den);
    { char *qs = mpz_get_str(NULL, 10, q), *rs = mpz_get_str(NULL, 10, r); size_t rl = strlen(rs);
      printf("SCORE_DEC40_TRUNC=%s.", qs); for (size_t k = rl; k < 40; k++) putchar('0'); printf("%s\n", rs); free(qs); free(rs); }

    /* ---- near-max counts */
    {
        mpz_t d, lhs, ten10, Mrel; mpz_inits(d, lhs, ten10, Mrel, NULL);
        mpz_ui_pow_ui(ten10, 10, 10);
        long long n_abs = 0, n_rel = 0, n_same = 0;
        int sgn = mpz_sgn(cz[mstar]);
        for (size_t m = 0; m < Lc; m++) {
            mpz_abs(absx, cz[m]); mpz_sub(d, M, absx);
            mpz_mul_ui(lhs, d, 2 * (u64)N); mpz_mul(lhs, lhs, ten10);
            if (mpz_cmp(lhs, S2) <= 0) n_abs++;
            mpz_mul(lhs, d, ten10);
            if (mpz_cmp(lhs, M) <= 0) n_rel++;
            if (sgn > 0) mpz_sub(d, M, cz[m]); else mpz_add(d, M, cz[m]);
            mpz_mul_ui(lhs, d, 2 * (u64)N); mpz_mul(lhs, lhs, ten10);
            if (mpz_cmp(lhs, S2) <= 0) n_same++;
        }
        outl("NEAR_MAX_ABS_1E-10_COUNT", n_abs); outl("NEAR_MAX_REL_1E-10_COUNT", n_rel); outl("NEAR_MAX_ABS_1E-10_SAMESIGN_COUNT", n_same);
        mpz_clears(d, lhs, ten10, Mrel, NULL);
    }

    /* ---- hash of full autoconvolution vector */
    {
        sha256_ctx hc; sha256_init(&hc); char h2[65];
        char *buf = malloc(mpz_sizeinbase(M, 10) + 8);
        for (size_t m = 0; m < Lc; m++) { mpz_get_str(buf, 10, cz[m]); sha256_update(&hc, buf, strlen(buf)); sha256_update(&hc, "\n", 1); }
        sha256_final_hex(&hc, h2); outs("C_VECTOR_SHA256", h2); free(buf);
    }

    /* ---- bound and metadata */
    char failures[2048] = ""; int nfail = 0, meta_fail = 0;
    #define ADDFAIL(...) do { char _m[512]; snprintf(_m, sizeof _m, __VA_ARGS__); if (nfail++) strncat(failures, "; ", sizeof failures - strlen(failures) - 1); strncat(failures, _m, sizeof failures - strlen(failures) - 1); } while (0)
    mpz_t l1, r1; mpz_inits(l1, r1, NULL);
    mpz_mul(l1, num, bden); mpz_mul(r1, bnum, den);
    int lt = mpz_cmp(l1, r1) < 0;
    { char *a = mpz_get_str(NULL, 10, bnum), *b = mpz_get_str(NULL, 10, bden); printf("BOUND=%s/%s\n", a, b); free(a); free(b); }
    outs("SCORE_LT_BOUND", lt ? "TRUE" : "FALSE");
    if (!lt) { char *a = mpz_get_str(NULL, 10, bnum), *b = mpz_get_str(NULL, 10, bden); ADDFAIL("score is not strictly below the bound %s/%s", a, b); free(a); free(b); }
    mpz_t *computed[5] = { NULL, &Mv, &S, &num, &den };
    for (int k = 1; k < 5; k++) if (meta[k].present) {
        int ok = 0;
        if (meta[k].text) { mpz_t dv; mpz_init_set_str(dv, meta[k].text, 10); ok = mpz_cmp(dv, *computed[k]) == 0; mpz_clear(dv); }
        if (!ok) { meta_fail = 1; ADDFAIL("declared %s=%s != computed", meta[k].key, meta[k].text ? meta[k].text : "(non-integer)"); }
    }
    if (have_claim) {
        if (claim_not_string) reject("claim field is not a string");
        /* exact plain-decimal parse */
        const char *t = claim; while (*t == ' ') t++;
        int neg = *t == '-'; if (neg) t++;
        size_t ndig = 0, nfrac = 0; int dot = 0; char digits[512]; size_t nd = 0;
        for (const char *p = t; *p && *p != ' '; p++) {
            if (*p == '.') { if (dot++) reject("claim field is not a plain decimal"); continue; }
            if (*p < '0' || *p > '9' || nd >= 500) reject("claim field is not a plain decimal");
            digits[nd++] = *p; ndig++; if (dot) nfrac++;
        }
        digits[nd] = 0;
        if (ndig == 0) reject("claim field is not a plain decimal");
        mpz_t cn, cd; mpz_init_set_str(cn, digits, 10); mpz_init(cd); mpz_ui_pow_ui(cd, 10, nfrac); if (neg) mpz_neg(cn, cn);
        mpz_mul(l1, num, cd); mpz_mul(r1, cn, den);
        int ok = mpz_cmp(l1, r1) <= 0;
        outs("SCORE_LE_DECLARED_CLAIM", ok ? "TRUE" : "FALSE");
        if (!ok) { meta_fail = 1; ADDFAIL("declared claim %s is below the exact score", claim); }
        mpz_clears(cn, cd, NULL);
    }
    outs("METADATA_CONSISTENT", meta_fail ? "FALSE" : "TRUE");
    printf("ELAPSED_SECONDS=%.2f\n", now_s() - t_start);
    if (nfail) reject(failures);
    outs("VERDICT", "ACCEPT");
    return 0;
}
