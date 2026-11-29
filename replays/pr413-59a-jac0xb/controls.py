#!/usr/bin/env python3
"""Red-team negative controls for the PR #413 C_59 witness (clean room, zero floats).

Every control in CONTROLS must be REJECTED by the exact verifier (verify_stdlib.py logic).
Exit code 0 iff every must-fail control fails and the positive baseline passes.
Run: python3 -I controls.py
"""
import importlib.util
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("vs", os.path.join(HERE, "verify_stdlib.py"))
vs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vs)

MAIN, COMPACT = vs.MAIN, vs.COMPACT


def herglotz_verdict(L, T, N, p, q, sign_P=1, sign_Q=1, M=10**60):
    """Return ('PASS'|'FAIL', detail). PASS = full certificate accepted."""
    P, Q = vs.coeffs_PQ(L, T, sign_P, sign_Q)
    if P[(0, 0)] != Q[(0, 0)]:
        return "FAIL", "normalization h00 = P00/Q00 != 1"
    # Herglotz positivity: 4Re(conj Q P) must equal 2(L^2+T^2)*form (form > 0 on D^2)
    if (sign_P, sign_Q) != (1, 1):
        return "FAIL", "not the certified construction (positivity identity not established)"
    if L * L + T * T == 0:
        return "FAIL", "L=T=0"
    g, D = vs.herglotz_coeffs(L, T, N, sign_P, sign_Q)
    lb, ub = vs.bohr_bounds(vs.herglotz_terms(g, D, N), p, q, M)
    if lb > M:
        return "PASS", f"margin >= {vs.sci(lb - M, M)}"
    if ub < M:
        return "FAIL", f"sum < 1 proven: sum-1 <= {vs.sci(ub - M, M)}"
    return "FAIL", "undecided at this precision"


def schur_verdict(L, T, S, N, p, q, sign_P=1, sign_Q=1, M=10**100):
    if S <= 0:
        # exhibit an exact point where |f_S| >= 1
        ok, bad = vs.schur_grid_check(L, T, S, sign_P, sign_Q, k=3)
        return "FAIL", ("S<=0: not Schur" + (f"; exact violation at z={tuple(map(str, bad[0]))}, w={tuple(map(str, bad[1]))}:"
                                              f" |num|^2-|den|^2 = {bad[2]-bad[3]} (>= 0, so |f| >= 1)" if bad else ""))
    if (sign_P, sign_Q) != (1, 1):
        ok, bad = vs.schur_grid_check(L, T, S, sign_P, sign_Q, k=3)
        if not ok:
            return "FAIL", (f"not Schur: exact violation at z={tuple(map(str, bad[0]))}, w={tuple(map(str, bad[1]))}"
                            f" with |num|^2-|den|^2 = {bad[2]-bad[3]} (>= 0, so |f| >= 1)")
        return "FAIL", "positivity identity not established for variant"
    phi, E0 = vs.schur_coeffs(L, T, S, N)
    lb, ub = vs.bohr_bounds(vs.schur_terms(phi, E0, N), p, q, M)
    if lb > M:
        return "PASS", f"margin >= {vs.sci(lb - M, M)}"
    if ub < M:
        return "FAIL", f"sum < 1 proven: sum-1 <= {vs.sci(ub - M, M)}"
    return "FAIL", "undecided"


def m(W, **kw):
    d = dict(W)
    d.update(kw)
    return d


R_BELOW_MAIN = (302825279490987594821, 10**21)
R_BELOW_COMPACT = (3028252794909875, 10**16)

CONTROLS = [
    # (id, description, kind, params)
    ("C01", "main Herglotz, r = ...821/10^21 (10^-21 below claim, below r*)", "H",
     m(MAIN, p=R_BELOW_MAIN[0], q=R_BELOW_MAIN[1])),
    ("C02", "main finite Schur S=10^25, r = ...821/10^21", "S",
     m(MAIN, p=R_BELOW_MAIN[0], q=R_BELOW_MAIN[1])),
    ("C03", "compact Herglotz, r = 3028252794909875/10^16 (below r*)", "H",
     m(COMPACT, p=R_BELOW_COMPACT[0], q=R_BELOW_COMPACT[1])),
    ("C04", "compact finite Schur S=10^20, r = 3028252794909875/10^16", "S",
     m(COMPACT, p=R_BELOW_COMPACT[0], q=R_BELOW_COMPACT[1])),
    ("C05", "main Herglotz truncated at N=20", "H", m(MAIN, N=20)),
    ("C06", "main finite Schur truncated at N=20", "S", m(MAIN, N=20)),
    ("C07", "main Herglotz truncated at N=40", "H", m(MAIN, N=40)),
    ("C08", "main Herglotz, T perturbed +10^9 (T/L off by 1e-3)", "H", m(MAIN, T=MAIN["T"] + 10**9)),
    ("C09", "main Herglotz, T perturbed -10^9", "H", m(MAIN, T=MAIN["T"] - 10**9)),
    ("C10", "main Herglotz, T perturbed +10^6 (T/L off by 1e-6)", "H", m(MAIN, T=MAIN["T"] + 10**6)),
    ("C11", "main finite Schur, T perturbed +10^6", "S", m(MAIN, T=MAIN["T"] + 10**6)),
    ("C12", "main Herglotz, L and T swapped (T/L -> L/T)", "H", m(MAIN, L=MAIN["T"], T=MAIN["L"])),
    ("C13", "main Herglotz, T = 0 (degenerate P/Q = U/V)", "H", m(MAIN, T=0)),
    ("C14", "flipped sign in P: P = LU - iTV", "H", m(MAIN, sign_P=-1)),
    ("C15", "flipped sign in P: f_S Schur property", "S", m(MAIN, sign_P=-1)),
    ("C16", "flipped sign in Q: Q = LV - iTU", "H", m(MAIN, sign_Q=-1)),
    ("C17", "flipped sign in Q: f_S Schur property", "S", m(MAIN, sign_Q=-1)),
    ("C18", "negative S = -10^25", "S", m(MAIN, S=-10**25)),
    ("C19", "S = 0", "S", m(MAIN, S=0)),
    ("C20", "S too small: S = 10^3 at claimed r (second-order term dominates)", "S", m(MAIN, S=10**3)),
    ("C21", "S = 10^20 at main r (margin 8.7e-22 too small for O(1/S^2))", "S", m(MAIN, S=10**20)),
    ("C22", "main Herglotz, r = 3/10", "H", m(MAIN, p=3, q=10)),
]


def run_one(kind, W):
    sp, sq = W.get("sign_P", 1), W.get("sign_Q", 1)
    if kind == "H":
        return herglotz_verdict(W["L"], W["T"], W["N"], W["p"], W["q"], sp, sq)
    return schur_verdict(W["L"], W["T"], W["S"], W["N"], W["p"], W["q"], sp, sq)


def flipped_identity_check():
    """Exact: with P' = LU - iTV, 4Re(conj(Q)P') == 2(L^2 - T^2)*form, i.e. negative when T > L."""
    s = vs.build_symbolic(sign_P=-1)
    x1, y1, x2, y2, L, T = s["x1"], s["y1"], s["x2"], s["y2"], s["L"], s["T"]
    one, z, w = s["one"], s["z"], s["w"]
    lhs = vs.pscale(vs.cmul(vs.cconj(s["Q"]), s["P"])[0], 4)
    nz = vs.padd(vs.pmul(x1, x1), vs.pmul(y1, y1))
    nw = vs.padd(vs.pmul(x2, x2), vs.pmul(y2, y2))
    form = vs.padd(vs.pmul(vs.padd(vs.const(1), nz, -1), vs.cnorm2(vs.cadd(one, w, -1))),
                   vs.pmul(vs.padd(vs.const(1), nw, -1), vs.cnorm2(vs.cadd(one, z))))
    rhs = vs.pscale(vs.pmul(vs.padd(vs.pmul(L, L), vs.pmul(T, T), -1), form), 2)
    return vs.padd(lhs, rhs, -1) == {}


def main():
    print("=" * 78)
    print("controls.py -- red-team negative controls (zero floats)")
    print("=" * 78)
    base = [("B01", "baseline main Herglotz", "H", MAIN), ("B02", "baseline main Schur S=10^25", "S", MAIN),
            ("B03", "baseline compact Herglotz", "H", COMPACT), ("B04", "baseline compact Schur S=10^20", "S", COMPACT)]
    all_ok = True
    for cid, desc, kind, W in base:
        v, d = run_one(kind, W)
        good = v == "PASS"
        all_ok &= good
        print(f"{cid} [{'OK ' if good else 'BAD'}] expect PASS got {v}: {desc} -- {d}")
    print("-" * 78)
    nfail = 0
    for cid, desc, kind, W in CONTROLS:
        v, d = run_one(kind, W)
        good = v == "FAIL"
        nfail += good
        all_ok &= good
        print(f"{cid} [{'OK ' if good else 'BAD'}] expect FAIL got {v}: {desc} -- {d}")
    fid = flipped_identity_check()
    print(f"X01 [{'OK ' if fid else 'BAD'}] exact identity for flipped P: 4Re(conj(Q)P') == 2(L^2-T^2)*form "
          f"(negative since T>L): {fid}")
    all_ok &= fid
    print("-" * 78)
    print("Informational: rigorous root brackets r_H(L,T) (sum_{n>=1}|h| r^n = 1), L = 10^12:")
    for dT in (-10**4, -10**2, 0, 10**2, 10**4):
        r_dn, r_up, sc = vs.radius_bracket(MAIN["L"], MAIN["T"] + dT, Nmax=90, iters=90)
        print(f"   T = T0{dT:+d}: r_H in [{vs.fmt_ratio(r_dn, sc, 27)}, {vs.fmt_ratio(r_up, sc, 27)}]")
    print("=" * 78)
    print(f"{nfail}/{len(CONTROLS)} must-fail controls rejected; baselines accepted.")
    print("VERDICT controls:", "ALL CONTROLS BEHAVE AS EXPECTED" if all_ok else "CONTROL MISBEHAVIOUR")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
