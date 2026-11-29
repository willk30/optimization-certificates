#!/usr/bin/env python3
"""Clean-room exact verifier for the bidegree-(1,1) Herglotz/Schur Bohr witness (C_59 = K_2).

Written from the mathematical specification only (before reading any upstream code).
Pure stdlib, zero floating point: Python ints, Fractions, Gaussian integers as (re, im) int pairs,
math.isqrt for certified square-root bounds.

Construction (spec):
    U = (1+z)(1-w),  V = 1 + z w
    P = L U + i T V,  Q = L V + i T U
    H = P / Q                       (Herglotz: Re H > 0 on D^2, H(0,0) = 1)
    f_S = (S Q - P) / (S Q + P)     (Schur for every S > 0)

Bohr sum at radius r = p/q:  B_N(f, r) = sum_{0<=j+k<=N} |c_jk| r^(j+k).
A Schur f with B_N(f, r) > 1 shows K_2 < r (finite positive sum, continuous in r).

Run: python3 -I verify_stdlib.py
"""
import sys
from fractions import Fraction
from math import isqrt

# ---------------------------------------------------------------------------
# Witnesses (from the spec)
# ---------------------------------------------------------------------------
MAIN = dict(name="main", L=10**12, T=1226959270039, N=56,
            p=302825279490987594822, q=10**21, S=10**25)
COMPACT = dict(name="compact", L=10**9, T=1226959270, N=44,
               p=3028252794909876, q=10**16, S=10**20)

# ---------------------------------------------------------------------------
# Part (a): exact multivariate polynomial identities over Z
# ---------------------------------------------------------------------------
# variables: x1 y1 x2 y2 L T S   (z = x1 + i y1, w = x2 + i y2)
NV = 7


def var(i):
    e = [0] * NV
    e[i] = 1
    return {tuple(e): 1}


def const(c):
    return {tuple([0] * NV): c} if c else {}


def padd(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + s * v
        if r[k] == 0:
            del r[k]
    return r


def pmul(a, b):
    r = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            r[k] = r.get(k, 0) + va * vb
    return {k: v for k, v in r.items() if v}


def pscale(a, c):
    return {k: v * c for k, v in a.items() if v * c}


# complex polynomials: (re, im)
def cadd(a, b, s=1):
    return (padd(a[0], b[0], s), padd(a[1], b[1], s))


def cmul(a, b):
    return (padd(pmul(a[0], b[0]), pmul(a[1], b[1]), -1),
            padd(pmul(a[0], b[1]), pmul(a[1], b[0])))


def cconj(a):
    return (a[0], pscale(a[1], -1))


def creal(r):
    return (r, {})


def cimagunit(r):  # i * r for real poly r
    return ({}, r)


def cnorm2(a):  # |a|^2 as real poly
    return padd(pmul(a[0], a[0]), pmul(a[1], a[1]))


def build_symbolic(sign_P=1, sign_Q=1):
    x1, y1, x2, y2, L, T, S = (var(i) for i in range(NV))
    one = creal(const(1))
    z = (x1, y1)
    w = (x2, y2)
    U = cmul(cadd(one, z), cadd(one, w, -1))
    V = cadd(one, cmul(z, w))
    P = cadd(cmul(creal(L), U), cmul(cimagunit(pscale(T, sign_P)), V))
    Q = cadd(cmul(creal(L), V), cmul(cimagunit(pscale(T, sign_Q)), U))
    return dict(x1=x1, y1=y1, x2=x2, y2=y2, L=L, T=T, S=S, z=z, w=w, U=U, V=V, P=P, Q=Q, one=one)


def part_a(verbose=True):
    s = build_symbolic()
    x1, y1, x2, y2, L, T, S = s["x1"], s["y1"], s["x2"], s["y2"], s["L"], s["T"], s["S"]
    z, w, P, Q, U, V, one = s["z"], s["w"], s["P"], s["Q"], s["U"], s["V"], s["one"]
    # LHS = 4 Re(conj(Q) P)
    lhs = pscale(cmul(cconj(Q), P)[0], 4)
    # RHS = 2 (L^2+T^2) ((1-|z|^2)|1-w|^2 + (1-|w|^2)|1+z|^2)
    nz = padd(pmul(x1, x1), pmul(y1, y1))
    nw = padd(pmul(x2, x2), pmul(y2, y2))
    form = padd(pmul(padd(const(1), nz, -1), cnorm2(cadd(one, w, -1))),
                pmul(padd(const(1), nw, -1), cnorm2(cadd(one, z))))
    rhs = pscale(pmul(padd(pmul(L, L), pmul(T, T)), form), 2)
    id1 = padd(lhs, rhs, -1) == {}
    # Schur identity: |SQ+P|^2 - |SQ-P|^2 = 4 S Re(conj(Q) P)
    SQ = cmul(creal(S), Q)
    schur_lhs = padd(cnorm2(cadd(SQ, P)), cnorm2(cadd(SQ, P, -1)), -1)
    schur_rhs = pmul(S, lhs)
    id2 = padd(schur_lhs, schur_rhs, -1) == {}
    # P(0,0) = Q(0,0) = L + iT  =>  H(0,0) = 1
    if verbose:
        print("[a] identity 4Re(conj(Q)P) == 2(L^2+T^2)((1-|z|^2)|1-w|^2+(1-|w|^2)|1+z|^2):",
              "EXACT (polynomial in Z[x1,y1,x2,y2,L,T])" if id1 else "FAILED")
        print("[a] identity |SQ+P|^2 - |SQ-P|^2 == 4 S Re(conj(Q)P):",
              "EXACT (polynomial in Z[x1,y1,x2,y2,L,T,S])" if id2 else "FAILED")
        print("[a] positivity: on D^2, 1-|z|^2>0, 1-|w|^2>0, |1-w|^2>0 (w!=1), |1+z|^2>=0,"
              " so form>0; with L^2+T^2>0, Re(conj(Q)P)>0.")
        print("[a] => Q!=0, Re(P/Q)>0 (Herglotz); for S>0: |SQ-P|<|SQ+P| so SQ+P!=0 and |f_S|<1"
              " (f_S holomorphic Schur on D^2).")
    return id1 and id2


def sym_real_part_coeff_sign(sign_P, sign_Q):
    """For red-team: return the polynomial 4Re(conj(Q)P) - 2(L^2+T^2)*form for a variant."""
    s = build_symbolic(sign_P, sign_Q)
    lhs = pscale(cmul(cconj(s["Q"]), s["P"])[0], 4)
    return lhs


# ---------------------------------------------------------------------------
# Exact pointwise check |f_S| < 1 at rational points (for controls / sanity)
# ---------------------------------------------------------------------------
def fS_point(L, T, S, z, w, sign_P=1, sign_Q=1):
    """z, w as (Fraction re, Fraction im). Returns (|num|^2, |den|^2) exact Fractions."""
    def m(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def ad(a, b, s=1):
        return (a[0] + s * b[0], a[1] + s * b[1])
    one = (Fraction(1), Fraction(0))
    U = m(ad(one, z), ad(one, w, -1))
    V = ad(one, m(z, w))
    P = ad(m((Fraction(L), Fraction(0)), U), m((Fraction(0), Fraction(sign_P * T)), V))
    Q = ad(m((Fraction(L), Fraction(0)), V), m((Fraction(0), Fraction(sign_Q * T)), U))
    SQ = m((Fraction(S), Fraction(0)), Q)
    num = ad(SQ, P, -1)
    den = ad(SQ, P)
    return num[0] ** 2 + num[1] ** 2, den[0] ** 2 + den[1] ** 2


def rational_grid(k=6):
    """Points with |z|<1 on a polar-ish rational grid (exact)."""
    pts = []
    for a in range(-k, k + 1):
        for b in range(-k, k + 1):
            zr, zi = Fraction(a, k + 1), Fraction(b, k + 1)
            if zr * zr + zi * zi < 1:
                pts.append((zr, zi))
    return pts


def schur_grid_check(L, T, S, sign_P=1, sign_Q=1, k=4):
    """Return (ok, violating point or None). ok means |f_S|<1 at every grid point pair."""
    g = rational_grid(k)
    for z in g:
        for w in g:
            n2, d2 = fS_point(L, T, S, z, w, sign_P, sign_Q)
            if d2 == 0 or n2 >= d2:
                return False, (z, w, n2, d2)
    return True, None


# ---------------------------------------------------------------------------
# Gaussian-integer helpers
# ---------------------------------------------------------------------------
def gm(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def ga(*xs):
    return (sum(x[0] for x in xs), sum(x[1] for x in xs))


def gneg(a):
    return (-a[0], -a[1])


def gpow(a, n):
    r = (1, 0)
    for _ in range(n):
        r = gm(r, a)
    return r


def gn2(a):
    return a[0] * a[0] + a[1] * a[1]


def coeffs_PQ(L, T, sign_P=1, sign_Q=1):
    """Coefficient dicts {(j,k): gaussian int} of P and Q (bidegree (1,1))."""
    tP, tQ = sign_P * T, sign_Q * T
    # U = 1 + z - w - zw ; V = 1 + zw
    U = {(0, 0): 1, (1, 0): 1, (0, 1): -1, (1, 1): -1}
    V = {(0, 0): 1, (1, 1): 1}
    keys = [(0, 0), (1, 0), (0, 1), (1, 1)]
    P = {k: (L * U.get(k, 0), tP * V.get(k, 0)) for k in keys}
    Q = {k: (L * V.get(k, 0), tQ * U.get(k, 0)) for k in keys}
    return P, Q


# ---------------------------------------------------------------------------
# Part (b): Herglotz coefficients of H = P/Q via direct recurrence
#   Q * H = P.  With D = Q00 and g_jk = h_jk * D^(j+k) (Gaussian integers):
#   g_jk = D^(n-1) P_jk - Q10 g_{j-1,k} - Q01 g_{j,k-1} - Q11 D g_{j-1,k-1},  n=j+k>=1
#   g_00 = P00 (h_00 = P00/Q00)
# ---------------------------------------------------------------------------
def herglotz_coeffs(L, T, N, sign_P=1, sign_Q=1):
    P, Q = coeffs_PQ(L, T, sign_P, sign_Q)
    D = Q[(0, 0)]
    assert P[(0, 0)] == D, "normalization P00 == Q00 fails"
    g = {(0, 0): (1, 0)}  # h00 = P00/Q00 = 1 exactly, scaled by D^0
    Dp = [gpow(D, i) for i in range(N + 1)]
    for n in range(1, N + 1):
        for j in range(n + 1):
            k = n - j
            acc = gm(Dp[n - 1], P.get((j, k), (0, 0))) if (j, k) in P else (0, 0)
            if j >= 1:
                acc = ga(acc, gneg(gm(Q[(1, 0)], g[(j - 1, k)])))
            if k >= 1:
                acc = ga(acc, gneg(gm(Q[(0, 1)], g[(j, k - 1)])))
            if j >= 1 and k >= 1:
                acc = ga(acc, gneg(gm(gm(Q[(1, 1)], D), g[(j - 1, k - 1)])))
            g[(j, k)] = acc
    return g, D


def check_herglotz_product(L, T, N, g, D, sign_P=1, sign_Q=1):
    """Independent check: (Q * H)_jk == P_jk exactly for all j+k<=N (in scaled integers)."""
    P, Q = coeffs_PQ(L, T, sign_P, sign_Q)
    # (Q*H)_jk * D^n = sum_ab Q_ab * g_{j-a,k-b} * D^(a+b)
    for n in range(N + 1):
        Dn = gpow(D, n)
        for j in range(n + 1):
            k = n - j
            acc = (0, 0)
            for (a, b), qab in Q.items():
                if a <= j and b <= k:
                    acc = ga(acc, gm(gm(qab, gpow(D, a + b)), g[(j - a, k - b)]))
            target = gm(P.get((j, k), (0, 0)), Dn)
            if acc != target:
                return False
    return True


def bohr_bounds(terms, p, q, M):
    """terms: iterable of (n, A, Bden) meaning |c| = sqrt(A / Bden), at degree n.
    Returns (sum_lb, sum_ub) integers with sum_lb/M <= sum |c| r^n <= sum_ub/M, r = p/q.
    Each term: x = A p^(2n) M^2 / (Bden q^(2n));  floor(sqrt(floor x)) <= sqrt(x) <= isqrt(ceil x)+1.
    """
    lb = ub = 0
    cache = {}
    for n, A, Bden in terms:
        key = (n, Bden)
        if key not in cache:
            cache[key] = (p ** (2 * n) * M * M, Bden * q ** (2 * n))
        num, den = cache[key]
        X = A * num
        fl = X // den
        s = isqrt(fl)
        lb += s
        ce = fl if fl * den == X else fl + 1
        su = isqrt(ce)
        if su * su < ce:
            su += 1
        ub += su
    return lb, ub


def herglotz_terms(g, D, N, include_zero=False):
    B = gn2(D)
    Bn = [B ** n for n in range(N + 1)]
    for (j, k), v in g.items():
        n = j + k
        if n > N or (n == 0 and not include_zero):
            continue
        yield n, gn2(v), Bn[n]


def fmt_ratio(num, M, digits=30):
    """Exact decimal string of num/M truncated (num, M ints; M power of 10)."""
    sign = "-" if num < 0 else ""
    num = abs(num)
    ip, fp = divmod(num, M)
    s = str(fp).rjust(len(str(M)) - 1, "0")
    return f"{sign}{ip}.{s[:digits]}"


def sci(num, M):
    """num/M as a short exact-derived scientific string (no floats: integer digit ops)."""
    if num == 0:
        return "0"
    sign = "-" if num < 0 else "+"
    a = abs(num)
    e = len(str(a)) - (len(str(M)) - 1)
    d = str(a)
    return f"{sign}{d[0]}.{d[1:13]}e{e - 1}"


def part_b(W, M=10**60, verbose=True):
    L, T, N, p, q = W["L"], W["T"], W["N"], W["p"], W["q"]
    g, D = herglotz_coeffs(L, T, N)
    prod_ok = check_herglotz_product(L, T, N, g, D)
    h00_one = g[(0, 0)] == (1, 0)
    lb, ub = bohr_bounds(herglotz_terms(g, D, N), p, q, M)
    ok = lb > M
    if verbose:
        print(f"[b:{W['name']}] L={L} T={T} N={N} r={p}/{q}")
        print(f"[b:{W['name']}] h00 = P00/Q00 = 1 exactly: {h00_one};  Q*H == P (all j+k<={N}): {prod_ok}")
        print(f"[b:{W['name']}] |h10| = |h01| = 1 exactly: {gn2(g[(1,0)]) == gn2(D) and gn2(g[(0,1)]) == gn2(D)}")
        print(f"[b:{W['name']}] sum_(1<=j+k<={N}) |h_jk| r^(j+k) in [LB, UB] with scale M=10^{len(str(M))-1}:")
        print(f"[b:{W['name']}]   SUM_LB={lb}")
        print(f"[b:{W['name']}]   SUM_UB={ub}")
        print(f"[b:{W['name']}]   margin (sum-1) >= {sci(lb - M, M)}  (exact LB numerator {lb - M} / 10^{len(str(M))-1})")
        print(f"[b:{W['name']}]   margin (sum-1) <= {sci(ub - M, M)}")
        print(f"[b:{W['name']}] Herglotz criterion sum > h00 = 1: {'PASS' if ok else 'FAIL'}")
    return dict(ok=ok and prod_ok and h00_one, lb=lb, ub=ub, M=M, g=g, D=D)


# ---------------------------------------------------------------------------
# Part (c): explicit finite Schur f_S = (SQ-P)/(SQ+P), direct division
#   E = SQ + P, F = SQ - P, E0 = E00.  phi_jk = f_jk * E0^(n+1):
#   phi_jk = E0^n F_jk - E10 phi_{j-1,k} - E01 phi_{j,k-1} - E11 E0 phi_{j-1,k-1}
# ---------------------------------------------------------------------------
def schur_coeffs(L, T, S, N, sign_P=1, sign_Q=1):
    P, Q = coeffs_PQ(L, T, sign_P, sign_Q)
    keys = [(0, 0), (1, 0), (0, 1), (1, 1)]
    E = {k: ga(gm((S, 0), Q[k]), P[k]) for k in keys}
    F = {k: ga(gm((S, 0), Q[k]), gneg(P[k])) for k in keys}
    E0 = E[(0, 0)]
    if E0 == (0, 0):
        raise ZeroDivisionError("E00 = 0")
    E0p = [gpow(E0, i) for i in range(N + 1)]
    phi = {}
    for n in range(N + 1):
        for j in range(n + 1):
            k = n - j
            acc = gm(E0p[n], F[(j, k)]) if (j, k) in F else (0, 0)
            if j >= 1:
                acc = ga(acc, gneg(gm(E[(1, 0)], phi[(j - 1, k)])))
            if k >= 1:
                acc = ga(acc, gneg(gm(E[(0, 1)], phi[(j, k - 1)])))
            if j >= 1 and k >= 1:
                acc = ga(acc, gneg(gm(gm(E[(1, 1)], E0), phi[(j - 1, k - 1)])))
            phi[(j, k)] = acc
    return phi, E0


def schur_terms(phi, E0, N):
    B = gn2(E0)
    Bn = [B ** (n + 1) for n in range(N + 1)]
    for (j, k), v in phi.items():
        n = j + k
        if n <= N:
            yield n, gn2(v), Bn[n]


def part_c(W, M=10**100, verbose=True, S=None):
    L, T, N, p, q = W["L"], W["T"], W["N"], W["p"], W["q"]
    S = W["S"] if S is None else S
    phi, E0 = schur_coeffs(L, T, S, N)
    # f00 = (S-1)/(S+1) exactly
    f00_ok = gm(phi[(0, 0)], (S + 1, 0)) == gm(E0, (S - 1, 0))
    lb, ub = bohr_bounds(schur_terms(phi, E0, N), p, q, M)
    ok = lb > M and S > 0
    if verbose:
        print(f"[c:{W['name']}] f_S explicit, S={S}, N={N}, r={p}/{q}")
        print(f"[c:{W['name']}] f_00 = (S-1)/(S+1) exactly: {f00_ok}")
        print(f"[c:{W['name']}] sum_(0<=j+k<={N}) |f_jk| r^(j+k) in [LB, UB], scale M=10^{len(str(M))-1}:")
        print(f"[c:{W['name']}]   SUM_LB={lb}")
        print(f"[c:{W['name']}]   SUM_UB={ub}")
        print(f"[c:{W['name']}]   margin (sum-1) >= {sci(lb - M, M)}")
        print(f"[c:{W['name']}]   margin (sum-1) <= {sci(ub - M, M)}")
        print(f"[c:{W['name']}] Bohr sum > 1 (with S>0 => Schur by [a]): {'PASS' if ok else 'FAIL'}")
    return dict(ok=ok and f00_ok, lb=lb, ub=ub, M=M)


# ---------------------------------------------------------------------------
# Extra: rigorous bracket of the radius where the full Herglotz series hits 1
#   for the given (L,T): R(r) = sum_{n>=1} a_n r^n, a_n = sum_{j+k=n}|h_jk|.
#   Tail bound: Caratheodory on D^2 (Re H>0, H(0)=1) => |h_alpha| <= 2 for alpha != 0,
#   so tail_{n>N} <= sum_{n>N} 2(n+1) r^n.
# ---------------------------------------------------------------------------
def radius_bracket(L, T, Nmax=90, scale=10**70, iters=95):
    g, D = herglotz_coeffs(L, T, Nmax)
    B = gn2(D)
    an_lo = [0] * (Nmax + 1)
    an_hi = [0] * (Nmax + 1)
    for (j, k), v in g.items():
        n = j + k
        if n == 0:
            continue
        x = gn2(v) * scale * scale
        den = B ** n
        fl = x // den
        s = isqrt(fl)
        an_lo[n] += s
        an_hi[n] += s + 1
    # evaluate R at r = m/scale with integer fixed point
    def R(m, coeffs, upper):
        acc = 0
        rp = scale  # r^0 scaled
        for n in range(1, Nmax + 1):
            rp = (rp * m) // scale if not upper else -((-rp * m) // scale)
            acc += (coeffs[n] * rp) // scale if not upper else -((-coeffs[n] * rp) // scale)
        return acc
    def tail(m):  # upper bound on sum_{n>Nmax} 2(n+1) r^n, scaled, crude closed form check by summing 400 more + geometric
        acc = 0
        rp = scale
        for n in range(1, Nmax + 1):
            rp = -((-rp * m) // scale)
        for n in range(Nmax + 1, Nmax + 400):
            rp = -((-rp * m) // scale)
            acc += 2 * (n + 1) * rp
        return acc + scale // 10**40  # remaining beyond is < 10^-40 for r < 0.31
    # lower root: largest r with R_hi + tail < 1 ; upper root: smallest r with R_lo > 1
    lo, hi = 3 * scale // 10, 31 * scale // 100
    a, b = lo, hi
    for _ in range(iters):
        mid = (a + b) // 2
        if R(mid, an_lo, False) > scale:
            b = mid
        else:
            a = mid
    r_up = b  # R_lo(r_up) > 1 => true root <= r_up
    a, b = lo, hi
    for _ in range(iters):
        mid = (a + b) // 2
        if R(mid, an_hi, True) + tail(mid) < scale:
            a = mid
        else:
            b = mid
    r_dn = a  # R_hi + tail < 1 => true root >= r_dn
    return r_dn, r_up, scale


def main():
    print("=" * 78)
    print("verify_stdlib.py  (pure stdlib, exact integers/Fractions, zero floats)")
    print("=" * 78)
    all_ok = True
    ok_a = part_a()
    all_ok &= ok_a
    # sanity: exact pointwise Schur check on a rational grid
    for W in (MAIN, COMPACT):
        okg, bad = schur_grid_check(W["L"], W["T"], W["S"], k=3)
        print(f"[a:{W['name']}] exact grid check |f_S|<1 at rational points of D^2 (S={W['S']}): {okg}")
        all_ok &= okg
    for W in (MAIN, COMPACT):
        rb = part_b(W)
        all_ok &= rb["ok"]
    for W in (MAIN, COMPACT):
        rc = part_c(W)
        all_ok &= rc["ok"]
    # radius bracket for the main witness parameters (informational)
    r_dn, r_up, sc = radius_bracket(MAIN["L"], MAIN["T"])
    print(f"[x:main] rigorous bracket of root r_H(L,T) of sum_(n>=1) a_n r^n = 1 for main (L,T):")
    print(f"[x:main]   {fmt_ratio(r_dn, sc, 30)} <= r_H <= {fmt_ratio(r_up, sc, 30)}")
    print(f"[x:main]   claimed r = 0.{str(MAIN['p']).rjust(21, '0')};  r - r_H_upper = {sci(MAIN['p'] * sc // MAIN['q'] - r_up, sc)}")
    print("=" * 78)
    print("VERDICT verify_stdlib:", "ALL CHECKS PASS" if all_ok else "SOME CHECK FAILED")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
