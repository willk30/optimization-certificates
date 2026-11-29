#!/usr/bin/env python3 -I
"""Clean-room exact verifier #1 for the C_{1d} upper-bound certificate (PR #411).

Pure CPython stdlib only.  Run with `python3 -I`.

Mathematics (derived from the definition only):
  f = sum_i v_i * 1[a + i h, a + (i+1) h),  a = -1/4,  h = 1/(2N),  i = 0..N-1.
  (f*f)(t) is piecewise linear with knots t_k = 2a + k h (k = 0..2N); at the
  interior knot t_{m+1} it equals h * c_m with c_m = sum_{i+j=m} v_i v_j
  (m = 0..2N-2) and it vanishes at t_0, t_{2N}.  Hence
      sup_t |f*f(t)| = h * max_m |c_m|,   int f = h * S,  S = sum_i v_i,
      C(f) = sup|f*f| / (int f)^2 = 2N * max_m |c_m| / S^2   (exact rational).

Algorithm: carry-free Kronecker substitution.  With B = max|v_i|, the shifted
heights w_i = v_i + B lie in [0, 2B], so every coefficient of W(x)^2 lies in
[0, N (2B)^2] and fits in a fixed-width slot; one big-integer squaring gives
all coefficients of W^2 with no inter-slot carries.  Then
      V^2 = W^2 - 2B * V*U - B^2 * U^2,  U = 1 + x + ... + x^{N-1},
where (V*U)_m and (U^2)_m are window sums / window lengths (exact, O(N)).

Cross-checks: polynomial identity C(x) == V(x)^2 mod 2^61-1 at several points,
sum_m c_m == S^2, and an independent O(N) direct sum of the deciding knot.

Usage:
  python3 -I verify_kronecker.py CERT[.json|.json.gz] [--expect-sha256 HEX]
         [--bound-num INT --bound-den INT] [--cvec-out PATH]
Exit status 0 = ACCEPT, 1 = REJECT.
"""
import gzip
import hashlib
import json
import sys
import time
from math import gcd

DEFAULT_BOUND_NUM = 1451305475292589
DEFAULT_BOUND_DEN = 10 ** 15
MERSENNE61 = (1 << 61) - 1


class Reject(Exception):
    pass


def out(key, val):
    print(f"{key}={val}", flush=True)


def parse_args(argv):
    opts = {"cert": None, "sha": None, "bnum": DEFAULT_BOUND_NUM,
            "bden": DEFAULT_BOUND_DEN, "cvec": None}
    it = iter(argv)
    for a in it:
        if a == "--expect-sha256":
            opts["sha"] = next(it).strip().lower()
        elif a == "--bound-num":
            opts["bnum"] = int(next(it))
        elif a == "--bound-den":
            opts["bden"] = int(next(it))
        elif a == "--cvec-out":
            opts["cvec"] = next(it)
        elif opts["cert"] is None:
            opts["cert"] = a
        else:
            raise SystemExit("usage error: unexpected argument " + a)
    if opts["cert"] is None:
        raise SystemExit("usage: verify_kronecker.py CERT [--expect-sha256 HEX] "
                         "[--bound-num N --bound-den D]")
    if opts["bden"] <= 0:
        raise SystemExit("bound denominator must be positive")
    return opts


def no_duplicate_keys(pairs):
    d = {}
    for k, val in pairs:
        if k in d:
            raise Reject(f"duplicate JSON key {k!r}")
        d[k] = val
    return d


def reject_constant(name):
    raise Reject(f"non-finite JSON constant {name!r}")


def parse_decimal_string(s):
    """Exact parse of a plain decimal string like '1.451305475292589' -> (num, den)."""
    if not isinstance(s, str):
        raise Reject("claim field is not a string")
    t = s.strip()
    neg = t.startswith("-")
    if neg:
        t = t[1:]
    if t.count(".") > 1 or not t.replace(".", "").isdigit() or t in ("", "."):
        raise Reject(f"claim field {s!r} is not a plain decimal")
    ip, _, fp = t.partition(".")
    num = int((ip or "0") + fp)
    den = 10 ** len(fp)
    return (-num if neg else num), den


def kronecker_square(v):
    """Return c = v*v (list of length 2N-1) via carry-free Kronecker substitution."""
    n = len(v)
    B = max(abs(x) for x in v)
    two_b = 2 * B
    max_coef = n * two_b * two_b
    slot_bits = max_coef.bit_length() + 1
    sb = (slot_bits + 7) // 8                     # slot width in bytes
    packed = b"".join((x + B).to_bytes(sb, "little") for x in v)
    X = int.from_bytes(packed, "little")
    del packed
    t0 = time.time()
    Y = X * X
    t_sq = time.time() - t0
    del X
    L = 2 * n - 1
    raw = Y.to_bytes(sb * L, "little")            # OverflowError would mean a slot overflow
    del Y
    prefix = [0] * (n + 1)
    acc = 0
    for i, x in enumerate(v):
        acc += x
        prefix[i + 1] = acc
    c = [0] * L
    bsq = B * B
    frm = int.from_bytes
    for m in range(L):
        d = frm(raw[m * sb:(m + 1) * sb], "little")
        lo = m - n + 1 if m >= n else 0
        hi = m if m < n else n - 1
        c[m] = d - two_b * (prefix[hi + 1] - prefix[lo]) - bsq * (hi - lo + 1)
    return c, {"slot_bits": sb * 8, "B": B, "square_seconds": t_sq}


def horner_mod(coeffs, x, p):
    acc = 0
    for a in reversed(coeffs):
        acc = (acc * x + a) % p
    return acc


def run(opts):
    t_start = time.time()
    out("IMPL", "verify_kronecker.py (CPython %s, stdlib only)" % sys.version.split()[0])
    try:
        with open(opts["cert"], "rb") as fh:
            blob = fh.read()
    except OSError as e:
        raise Reject(f"cannot read certificate: {e}")
    sha = hashlib.sha256(blob).hexdigest()
    out("FILE_SHA256", sha)
    if opts["sha"] is not None:
        if sha != opts["sha"]:
            raise Reject(f"SHA-256 mismatch: expected {opts['sha']}, got {sha}")
        out("SHA256_MATCH", "TRUE")
    if blob[:2] == b"\x1f\x8b":
        try:
            blob = gzip.decompress(blob)
        except Exception as e:  # truncated / corrupt gzip (CRC, EOF)
            raise Reject(f"gzip decode failed: {type(e).__name__}: {e}")
    try:
        doc = json.loads(blob.decode("utf-8"), parse_constant=reject_constant,
                         object_pairs_hook=no_duplicate_keys)
    except Reject:
        raise
    except Exception as e:
        raise Reject(f"JSON parse failed: {type(e).__name__}: {e}")
    del blob
    if not isinstance(doc, dict):
        raise Reject("top-level JSON is not an object")
    if "v_int" not in doc or not isinstance(doc["v_int"], list):
        raise Reject("missing or non-list v_int")
    v = doc["v_int"]
    for idx, x in enumerate(v):
        if type(x) is not int:                     # rejects float, bool, str, null, list
            raise Reject(f"v_int[{idx}] is not an integer (got {type(x).__name__}: {x!r})")
    n = len(v)
    if "n" not in doc or type(doc["n"]) is not int:
        raise Reject("missing or non-integer field n")
    if doc["n"] != n:
        raise Reject(f"length mismatch: declared n={doc['n']} but len(v_int)={n}")
    if n < 1:
        raise Reject("empty height vector")
    S = sum(v)
    max_abs_v = max(abs(x) for x in v)
    out("N", n)
    out("S", S)
    out("MAX_ABS_V", max_abs_v)
    if S == 0:
        raise Reject("sum of heights is zero: int f = 0, ratio undefined")

    t0 = time.time()
    c, info = kronecker_square(v)
    t_kron = time.time() - t0
    out("KRONECKER_SLOT_BITS", info["slot_bits"])
    out("KRONECKER_SQUARE_SECONDS", "%.2f" % info["square_seconds"])
    L = 2 * n - 1

    # Cross-check 1: exact identity at x = 1.
    sum_c = sum(c)
    if sum_c != S * S:
        raise Reject("internal: sum_m c_m != S^2")
    out("SUM_C_EQUALS_S2", "TRUE")

    # Cross-check 2: polynomial identity mod 2^61-1 at several points.
    p = MERSENNE61
    pts = [2, p - 1, 3 ** 37 % p]
    for k in range(3):
        hsh = hashlib.sha256(b"c1d-kron-pt-%d-" % k + sha.encode()).digest()
        pts.append(2 + int.from_bytes(hsh, "big") % (p - 3))
    vm = [x % p for x in v]
    cm = [x % p for x in c]
    for x in pts:
        lhs = horner_mod(cm, x, p)
        rv = horner_mod(vm, x, p)
        if lhs != rv * rv % p:
            raise Reject(f"internal: polynomial identity failed mod 2^61-1 at x={x}")
    del vm, cm
    out("MOD_M61_IDENTITY_POINTS", len(pts))
    out("MOD_M61_IDENTITY", "TRUE")

    # Extremes.
    max_c = max(c)
    min_c = min(c)
    M = max(max_c, -min_c)
    argmax = [m for m in range(L) if abs(c[m]) == M]
    mstar = argmax[0]
    out("MAX_C_SIGNED", max_c)
    out("MIN_C_SIGNED", min_c)
    out("MAX_ABS_C", M)
    out("DECIDING_KNOT_M", mstar)
    out("DECIDING_KNOT_C", c[mstar])
    tn, td = mstar + 1 - n, 2 * n                  # t = -1/2 + (m+1) h = (m+1-N)/(2N)
    gt = gcd(abs(tn), td)
    out("DECIDING_KNOT_T", "%d/%d" % (tn // gt, td // gt))
    out("ARGMAX_COUNT", len(argmax))

    # Cross-check 3: independent direct O(N) sum at the deciding knot.
    lo = mstar - n + 1 if mstar >= n else 0
    hi = mstar if mstar < n else n - 1
    direct = 0
    for i in range(lo, hi + 1):
        direct += v[i] * v[mstar - i]
    if direct != c[mstar]:
        raise Reject("internal: direct deciding-knot sum disagrees with Kronecker")
    out("DIRECT_KNOT_SUM", direct)
    out("DIRECT_KNOT_SUM_MATCH", "TRUE")

    # Exact score.
    num0 = 2 * n * M
    den0 = S * S
    g = gcd(num0, den0)
    num, den = num0 // g, den0 // g
    out("SCORE_NUM", num)
    out("SCORE_DEN", den)
    ip = num // den
    frac = (num % den) * 10 ** 40 // den
    out("SCORE_DEC40_TRUNC", "%d.%040d" % (ip, frac))

    # Near-max knot counts (several readings of "within 1e-10 of max").
    s2 = den0
    near_abs = sum(1 for x in c if 2 * n * (M - abs(x)) * 10 ** 10 <= s2)
    near_rel = sum(1 for x in c if (M - abs(x)) * 10 ** 10 <= M)
    sgn = 1 if c[mstar] > 0 else -1
    near_abs_same_sign = sum(1 for x in c if 2 * n * (M - sgn * x) * 10 ** 10 <= s2)
    out("NEAR_MAX_ABS_1E-10_COUNT", near_abs)
    out("NEAR_MAX_REL_1E-10_COUNT", near_rel)
    out("NEAR_MAX_ABS_1E-10_SAMESIGN_COUNT", near_abs_same_sign)

    # Hash of the full autoconvolution vector (canonical decimal, one per line).
    hc = hashlib.sha256()
    chunk = []
    for x in c:
        chunk.append(str(x))
        if len(chunk) >= 65536:
            hc.update(("\n".join(chunk) + "\n").encode())
            chunk = []
    if chunk:
        hc.update(("\n".join(chunk) + "\n").encode())
    out("C_VECTOR_SHA256", hc.hexdigest())
    if opts["cvec"]:
        with open(opts["cvec"], "w") as fh:
            for x in c:
                fh.write(str(x) + "\n")

    failures = []
    # Bound comparison (strict).
    bnum, bden = opts["bnum"], opts["bden"]
    lt = num * bden < bnum * den
    out("BOUND", "%d/%d" % (bnum, bden))
    out("SCORE_LT_BOUND", "TRUE" if lt else "FALSE")
    if not lt:
        failures.append("score is not strictly below the bound %d/%d" % (bnum, bden))

    # Declared metadata must match exactly when present.
    checks = [("max_abs_v", max_abs_v), ("sum_v", S), ("score_num", num), ("score_den", den)]
    for key, val in checks:
        if key in doc:
            dv = doc[key]
            if type(dv) is not int or dv != val:
                failures.append(f"declared {key}={dv!r} != computed {val}")
    if "claim" in doc:
        cn, cd = parse_decimal_string(doc["claim"])
        ok = num * cd <= cn * den
        out("SCORE_LE_DECLARED_CLAIM", "TRUE" if ok else "FALSE")
        if not ok:
            failures.append(f"declared claim {doc['claim']} is below the exact score")
    out("METADATA_CONSISTENT", "TRUE" if not any(f.startswith("declared") for f in failures) else "FALSE")
    out("ELAPSED_SECONDS", "%.2f" % (time.time() - t_start))
    if failures:
        raise Reject("; ".join(failures))


def main():
    opts = parse_args(sys.argv[1:])
    try:
        run(opts)
    except Reject as e:
        out("REJECT_REASON", str(e))
        out("VERDICT", "REJECT")
        return 1
    out("VERDICT", "ACCEPT")
    return 0


if __name__ == "__main__":
    sys.exit(main())
