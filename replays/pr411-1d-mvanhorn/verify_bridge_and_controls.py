#!/usr/bin/env python3 -I
"""Off-knot / mathematical-bridge check and red-team controls for the PR #411 replay.

Pure CPython stdlib.  Shares no code with verify_kronecker.py or verify_c_ntt.c:
every quantity here is re-derived from the *definition*
    (f*f)(t) = int f(s) f(t-s) ds,   f = sum_i v_i 1[a + i h, a + (i+1) h),  a = -1/4, h = 1/(2N)
by exact interval-overlap integration (no convolution formula is assumed).

Part A  small-N exact bridge (Fractions): knot values, piecewise linearity on
        random off-knot rationals, support, int(f*f) = (int f)^2, sup at knots.
Part B  full-size bridge on the real certificate (exact integers): off-knot
        values of f*f near the deciding knot and at random pieces equal the
        linear interpolation of independently summed knot values; the sup over
        those pieces is attained at the knot; score = |f*f(t*)| / (int f)^2.
        Also spot-checks random c_m against the Kronecker c-vector dump.
Part C  red-team controls: mutated / malformed certificates must be REJECTED
        and valid ones ACCEPTED by BOTH verifiers; small random certificates are
        differentially checked against brute force.
"""
import gzip
import hashlib
import json
import os
import random
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

FAILS = []


def say(msg):
    print(msg, flush=True)


def check(cond, label):
    say(("PASS  " if cond else "FAIL  ") + label)
    if not cond:
        FAILS.append(label)


def args_dict(argv):
    d = {}
    it = iter(argv)
    for a in it:
        if a.startswith("--"):
            d[a[2:]] = next(it)
    return d


def read_kv(path):
    d = {}
    with open(path) as fh:
        for line in fh:
            if "=" in line:
                k, _, val = line.rstrip("\n").partition("=")
                d[k] = val
    return d


# ---------------------------------------------------------------- definition-level f*f
def overlap(lo1, hi1, lo2, hi2):
    return max(0, min(hi1, hi2) - max(lo1, lo2))


def ff_exact(v, t):
    """(f*f)(t) by direct overlap integration, exact Fraction, O(N^2)."""
    n = len(v)
    h = Fraction(1, 2 * n)
    a = Fraction(-1, 4)
    tot = Fraction(0)
    for i in range(n):
        lo_i, hi_i = a + i * h, a + (i + 1) * h
        for j in range(n):
            # s in cell_i and t - s in cell_j  <=>  s in (t - a - (j+1)h, t - a - j h]
            lo_j, hi_j = t - (a + (j + 1) * h), t - (a + j * h)
            ov = overlap(lo_i, hi_i, lo_j, hi_j)
            if ov:
                tot += v[i] * v[j] * ov
    return tot


def ff_scaled_full(v, K, p, q):
    """q/h * (f*f)(t) at t = -1/2 + (K + p/q) h, exact integer, O(N) (generic overlaps).

    Coordinates X = (s - a) q / h; cell_i = [i q, (i+1) q); the reflected cell j is
    (T - (j+1) q, T - j q] with T = (t - 2a) q / h = K q + p."""
    n = len(v)
    T = K * q + p
    tot = 0
    for i in range(n):
        lo_i, hi_i = i * q, (i + 1) * q
        base = (T - lo_i) // q
        for j in (base - 2, base - 1, base, base + 1):
            if 0 <= j < n:
                ov = min(hi_i, T - j * q) - max(lo_i, T - (j + 1) * q)
                if ov > 0:
                    tot += v[i] * v[j] * ov
    return tot


def knot_sum(v, m):
    n = len(v)
    lo = max(0, m - n + 1)
    hi = min(m, n - 1)
    return sum(v[i] * v[m - i] for i in range(lo, hi + 1))


def brute_score(v):
    """sup_t |f*f| / (int f)^2 using knot values obtained by overlap integration (O(N^3))."""
    n = len(v)
    S = sum(v)
    best = 0
    for K in range(0, 2 * n + 1):
        best = max(best, abs(ff_scaled_full(v, K, 0, 1)))     # = |f*f(t_K)| / h
    # sup|f*f| = h * best ; (int f)^2 = h^2 S^2  ->  best / (h S^2) = 2N best / S^2
    return Fraction(2 * n * best, S * S)


# ---------------------------------------------------------------- Part A
def part_a(rng):
    say("== Part A: small-N exact bridge from the definition ==")
    ok_all = True
    trials = 0
    for trial in range(60):
        n = rng.randint(1, 7)
        v = [rng.randint(-9, 9) for _ in range(n)]
        if sum(v) == 0:
            v[0] += 1
        h = Fraction(1, 2 * n)
        knots = [Fraction(-1, 2) + k * h for k in range(2 * n + 1)]
        c = [knot_sum(v, m) for m in range(2 * n - 1)]
        kv = [ff_exact(v, t) for t in knots]
        # knot values: 0 at the ends, h c_{k-1} inside
        ok = kv[0] == 0 and kv[-1] == 0 and all(kv[k] == h * c[k - 1] for k in range(1, 2 * n))
        # piecewise linear: random rationals inside every piece
        for k in range(2 * n):
            for _ in range(3):
                th = Fraction(rng.randint(1, 96), 97)
                t = knots[k] + th * h
                ok &= ff_exact(v, t) == (1 - th) * kv[k] + th * kv[k + 1]
        # support
        ok &= ff_exact(v, Fraction(-1, 2) - Fraction(1, 1000)) == 0
        ok &= ff_exact(v, Fraction(1, 2) + Fraction(1, 7)) == 0
        # int f*f = (int f)^2 (Simpson per piece with directly evaluated midpoints; exact for linear)
        integ = sum((kv[k] + 4 * ff_exact(v, knots[k] + h / 2) + kv[k + 1]) * h / 6 for k in range(2 * n))
        ok &= integ == (h * sum(v)) ** 2
        # sup over a fine rational grid never exceeds the max knot value
        mk = max(abs(x) for x in kv)
        grid = [Fraction(-1, 2) + Fraction(r, 50 * n) for r in range(0, 50 * n + 1)]
        ok &= max(abs(ff_exact(v, t)) for t in grid) == mk
        # closed form 2N max|c| / S^2
        ok &= Fraction(mk, (h * sum(v)) ** 2) == Fraction(2 * n * max(abs(x) for x in c), sum(v) ** 2)
        ok_all &= ok
        trials += 1
    check(ok_all, f"A: {trials} random small step functions: knot values, off-knot linearity, "
                  f"support, int(f*f)=(int f)^2, sup-at-knots, closed form 2N max|c|/S^2")
    # sanity: constant function on [-1/4,1/4] has ratio exactly 2
    check(brute_score([1]) == 2 and brute_score([5, 5, 5]) == 2, "A: constant f gives exactly 2")


# ---------------------------------------------------------------- Part B
def load_cert(path):
    with open(path, "rb") as fh:
        blob = fh.read()
    return json.loads(gzip.decompress(blob))


def part_b(cert_path, kron_kv, c_kv, cvec_path, rng):
    say("== Part B: full-size off-knot bridge on the real certificate ==")
    doc = load_cert(cert_path)
    v = doc["v_int"]
    n = len(v)
    S = sum(v)
    mstar = int(kron_kv["DECIDING_KNOT_M"])
    check(mstar == int(c_kv["DECIDING_KNOT_M"]), "B: both verifiers name the same deciding knot")
    t0 = time.time()
    cs = {m: knot_sum(v, m) for m in (mstar - 2, mstar - 1, mstar, mstar + 1, mstar + 2)}
    check(cs[mstar] == int(kron_kv["DECIDING_KNOT_C"]) == int(c_kv["DECIDING_KNOT_C"]),
          "B: independent direct sum c_{m*} equals both verifiers' DECIDING_KNOT_C")

    def kv_at(K):  # q/h * f*f(t_K) with q=1 is c_{K-1}
        return knot_sum(v, K - 1) if 1 <= K <= 2 * n - 1 else 0

    # Knot K = m*+1 is where |f*f| peaks.
    Kstar = mstar + 1
    val0 = ff_scaled_full(v, Kstar, 0, 1)
    check(val0 == cs[mstar], "B: overlap-integrated f*f at the deciding knot equals h*c_{m*}")
    samples = []
    for K, (p, q) in [(Kstar - 1, (1, 2)), (Kstar, (1, 2)), (Kstar - 1, (1, 3)), (Kstar, (7, 11)),
                      (Kstar - 1, (999, 1000)), (Kstar, (1, 1000))]:
        samples.append((K, p, q))
    for _ in range(4):
        K = rng.randint(0, 2 * n - 1)
        q = rng.randint(2, 10 ** 6)
        samples.append((K, rng.randint(1, q - 1), q))
    ok_lin = True
    ok_below = True
    for K, p, q in samples:
        direct = ff_scaled_full(v, K, p, q)
        interp = (q - p) * kv_at(K) + p * kv_at(K + 1)
        ok_lin &= direct == interp
        if K in (Kstar - 1, Kstar):
            ok_below &= abs(direct) < q * abs(cs[mstar])     # off-knot strictly below the peak
    check(ok_lin, f"B: {len(samples)} off-knot points: exact overlap integral == linear interpolation of knot values")
    check(ok_below, "B: on both pieces adjacent to t*, |f*f| off-knot is strictly below |f*f(t*)|")
    # score from the definition: |f*f(t*)| / (int f)^2 = h|c| / (h S)^2
    score = Fraction(abs(cs[mstar]) * 2 * n, S * S)
    claimed = Fraction(int(kron_kv["SCORE_NUM"]), int(kron_kv["SCORE_DEN"]))
    check(score == claimed == Fraction(int(c_kv["SCORE_NUM"]), int(c_kv["SCORE_DEN"])),
          "B: |f*f(t*)|/(int f)^2 from the definition equals both verifiers' exact score")
    bound = Fraction(1451305475292589, 10 ** 15)
    margin = bound - score
    say(f"INFO  exact margin bound - score = {margin.numerator}/{margin.denominator} ~ {float(margin):.6e}")
    check(margin > 0, "B: score < 1451305475292589/10^15 (strict)")
    # random spot checks of c_m against the Kronecker c-vector dump
    if cvec_path and os.path.exists(cvec_path):
        with open(cvec_path) as fh:
            cvec = [int(line) for line in fh]
        picks = [0, 1, n - 1, n, 2 * n - 2, mstar] + [rng.randint(0, 2 * n - 2) for _ in range(40)]
        check(len(cvec) == 2 * n - 1 and all(cvec[m] == knot_sum(v, m) for m in picks),
              f"B: {len(picks)} c_m spot-checked by direct summation against the Kronecker dump")
        hc = hashlib.sha256(("\n".join(str(x) for x in cvec) + "\n").encode()).hexdigest()
        check(hc == kron_kv["C_VECTOR_SHA256"] == c_kv["C_VECTOR_SHA256"],
              "B: dumped c-vector hash equals both verifiers' C_VECTOR_SHA256")
    say(f"INFO  Part B took {time.time() - t0:.1f}s")
    return doc, cs, score


# ---------------------------------------------------------------- Part C
def write_json_gz(path, doc=None, text=None):
    if text is None:
        text = json.dumps(doc, separators=(",", ":"))
    with open(path, "wb") as fh:
        fh.write(gzip.compress(text.encode(), mtime=0))


def part_c(cert_path, doc, cs, score, py, cbin, wd, logdir, sha_ok):
    say("== Part C: red-team / negative controls (both verifiers) ==")
    os.makedirs(wd, exist_ok=True)
    os.makedirs(logdir, exist_ok=True)
    v = doc["v_int"]
    n = len(v)
    mstar = int(cs and max(cs, key=lambda m: abs(cs[m])))
    base_meta = {k: doc[k] for k in doc if k != "v_int"}
    controls = []   # (id, description, cert path, extra args, expected)

    def add(cid, desc, path, extra, expected):
        controls.append((cid, desc, path, extra, expected))

    def mk(cid, mutate=None, meta=None, text=None):
        path = os.path.join(wd, cid + ".json.gz")
        if text is not None:
            write_json_gz(path, text=text)
        else:
            d = dict(doc) if meta is None else dict(meta)
            vv = list(v)
            if mutate:
                vv = mutate(vv)
            d["v_int"] = vv
            write_json_gz(path, d)
        return path

    add("C01", "original certificate, correct SHA-256", cert_path, ["--expect-sha256", sha_ok], "ACCEPT")
    bad_sha = sha_ok[:-1] + ("0" if sha_ok[-1] != "0" else "1")
    add("C02", "original certificate, corrupted expected SHA-256", cert_path, ["--expect-sha256", bad_sha], "REJECT")
    add("C03", "tampered bound 1451305475292588/10^15", cert_path,
        ["--bound-num", "1451305475292588", "--bound-den", str(10 ** 15)], "REJECT")
    d = dict(doc); d["claim"] = "1.451305475292588"
    add("C04", "JSON claim tampered to 1.451305475292588", mk("C04", meta=d), [], "REJECT")

    def plus1(vv):
        vv[mstar // 2] += 1
        return vv

    def minus1(vv):
        vv[0] -= 1
        return vv
    add("C05", f"height v[{mstar // 2}] +1, metadata unchanged", mk("C05", plus1), [], "REJECT")
    add("C06", "height v[0] -1, metadata unchanged", mk("C06", minus1), [], "REJECT")
    add("C07", "zero sum (v=[3,-1,-2])", mk("C07", meta={"n": 3}, mutate=lambda _: [3, -1, -2]),
        ["--bound-num", "100", "--bound-den", "1"], "REJECT")
    add("C08", "all-zero heights (n=4)", mk("C08", meta={"n": 4}, mutate=lambda _: [0, 0, 0, 0]),
        ["--bound-num", "100", "--bound-den", "1"], "REJECT")
    add("C09", "wrong length: last entry dropped, n=819200", mk("C09", lambda vv: vv[:-1]), [], "REJECT")
    add("C10", "wrong length: extra 0 appended, n=819200", mk("C10", lambda vv: vv + [0]), [], "REJECT")
    d = dict(doc); d["n"] = n + 1
    add("C11", "declared n = 819201", mk("C11", meta=d), [], "REJECT")

    def tofloat(vv):
        vv[5] = float(vv[5])
        return vv
    add("C12", "v[5] replaced by its float64 value", mk("C12", tofloat), [], "REJECT")
    small_meta = {"n": 4}
    add("C13", "integer-valued float token 12345.0", mk("C13", text='{"n":4,"v_int":[1,12345.0,3,4]}'),
        ["--bound-num", "100", "--bound-den", "1"], "REJECT")
    add("C14", "string entry \"123\"", mk("C14", text='{"n":4,"v_int":[1,"123",3,4]}'),
        ["--bound-num", "100", "--bound-den", "1"], "REJECT")
    add("C15", "boolean entry true", mk("C15", text='{"n":4,"v_int":[1,true,3,4]}'),
        ["--bound-num", "100", "--bound-den", "1"], "REJECT")
    add("C16", "null entry", mk("C16", text='{"n":4,"v_int":[1,null,3,4]}'),
        ["--bound-num", "100", "--bound-den", "1"], "REJECT")
    add("C17", "exponent token 1e3", mk("C17", text='{"n":4,"v_int":[1,1e3,3,4]}'),
        ["--bound-num", "100", "--bound-den", "1"], "REJECT")
    with open(cert_path, "rb") as fh:
        blob = fh.read()
    for cid, desc, data in [("C18", "truncated gzip payload (first half)", blob[: len(blob) // 2]),
                            ("C19", "gzip trailer (CRC32+ISIZE) removed", blob[:-8]),
                            ("C20", "one byte flipped mid-stream", blob[: len(blob) // 2] +
                             bytes([blob[len(blob) // 2] ^ 0x40]) + blob[len(blob) // 2 + 1:])]:
        path = os.path.join(wd, cid + ".json.gz")
        with open(path, "wb") as fh:
            fh.write(data)
        add(cid, desc, path, [], "REJECT")
    add("C21", "sign-flipped vector, stale metadata", mk("C21", lambda vv: [-x for x in vv]), [], "REJECT")
    d = dict(doc); d["sum_v"] = -doc["sum_v"]
    add("C22", "sign-flipped vector, consistent metadata (C(-f)=C(f): valid)",
        mk("C22", lambda vv: [-x for x in vv], meta=d), [], "ACCEPT")
    # large perturbation aimed at the deciding knot, metadata stripped -> must fail on the bound alone
    k = max((i for i in range(max(0, mstar - n + 1), min(mstar, n - 1) + 1) if 2 * i != mstar),
            key=lambda i: abs(v[mstar - i]))
    sgn = (1 if cs[mstar] > 0 else -1) * (1 if v[mstar - k] > 0 else -1)
    delta = sgn * 10 ** 12
    vp = list(v); vp[k] += delta
    cnew = knot_sum(vp, mstar)
    lower = Fraction(2 * n * abs(cnew), sum(vp) ** 2)     # score' >= this
    say(f"INFO  C23 perturbation v[{k}] += {delta}: score' >= {float(lower):.15f} (> bound: "
        f"{lower > Fraction(1451305475292589, 10 ** 15)})")
    check(lower > Fraction(1451305475292589, 10 ** 15), "C: C23 perturbation provably exceeds the bound")
    add("C23", f"v[{k}] += {delta} toward the deciding knot, metadata stripped",
        mk("C23", meta={"n": n}, mutate=lambda _: vp), [], "REJECT")
    add("C24", "original heights, metadata stripped (only n, v_int)", mk("C24", meta={"n": n}), [], "ACCEPT")
    add("C25", "tiny v=[1], bound 2000000001/10^9", mk("C25", meta={"n": 1}, mutate=lambda _: [1]),
        ["--bound-num", "2000000001", "--bound-den", str(10 ** 9)], "ACCEPT")
    add("C26", "tiny v=[1], bound exactly 2/1 (strict inequality)", os.path.join(wd, "C25.json.gz"),
        ["--bound-num", "2", "--bound-den", "1"], "REJECT")
    add("C27", "duplicate key n", mk("C27", text='{"n":3,"n":3,"v_int":[1,2,3]}'),
        ["--bound-num", "100", "--bound-den", "1"], "REJECT")
    d = dict(doc); d["score_num"] = doc["score_num"] + 1
    add("C28", "declared score_num + 1", mk("C28", meta=d), [], "REJECT")
    d = dict(doc); d["max_abs_v"] = doc["max_abs_v"] - 1
    add("C29", "declared max_abs_v - 1", mk("C29", meta=d), [], "REJECT")

    # differential small random certificates vs brute force
    rng = random.Random(20261128)
    small = []
    for r in range(24):
        nn = rng.randint(1, 24)
        mag = rng.choice([9, 10 ** 6, 2 ** 40, 2 ** 61])
        vv = [rng.randint(-mag, mag) for _ in range(nn)]
        if sum(vv) == 0:
            vv[0] += 1
        bs = brute_score(vv)
        cid = "R%02d" % r
        path = mk(cid, meta={"n": nn}, mutate=lambda _, vv=vv: vv)
        up = bs + Fraction(1, 10 ** 30)
        add(cid + "a", f"random N={nn} |v|<={mag}: bound = brute+1e-30", path,
            ["--bound-num", str(up.numerator), "--bound-den", str(up.denominator)], "ACCEPT")
        add(cid + "b", f"random N={nn}: bound = brute score exactly", path,
            ["--bound-num", str(bs.numerator), "--bound-den", str(bs.denominator)], "REJECT")
        small.append((cid, bs))

    def run_one(item):
        cid, desc, path, extra, expected = item
        res = {}
        for tag, cmd in (("py", [py, "-I", os.path.join(HERE, "verify_kronecker.py"), path] + extra),
                         ("c", [cbin, path] + extra)):
            t0 = time.time()
            pr = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.time() - t0
            with open(os.path.join(logdir, f"{cid}_{tag}.txt"), "w") as fh:
                fh.write(pr.stdout + pr.stderr)
            kv = {}
            for line in pr.stdout.splitlines():
                if "=" in line:
                    k2, _, v2 = line.partition("=")
                    kv[k2] = v2
            res[tag] = (kv.get("VERDICT", "NONE"), pr.returncode, kv.get("REJECT_REASON", ""), dt, kv)
        return item, res

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=12) as ex:
        results = list(ex.map(run_one, controls))
    say(f"INFO  ran {len(controls)} controls x 2 verifiers in {time.time() - t0:.1f}s")
    rows = []
    small_score = dict(small)
    all_ok = True
    for (cid, desc, path, extra, expected), res in results:
        py_v, py_rc, py_r, py_t, py_kv = res["py"]
        c_v, c_rc, c_r, c_t, c_kv = res["c"]
        ok = (py_v == expected and c_v == expected and
              py_rc == (0 if expected == "ACCEPT" else 1) and c_rc == (0 if expected == "ACCEPT" else 1))
        if cid[0] == "R":
            bs = small_score[cid[:3]]
            for kvx in (py_kv, c_kv):
                ok &= Fraction(int(kvx["SCORE_NUM"]), int(kvx["SCORE_DEN"])) == bs
        if py_v in ("ACCEPT", "REJECT") and "SCORE_NUM" in py_kv and "SCORE_NUM" in c_kv:
            ok &= (py_kv["SCORE_NUM"], py_kv["SCORE_DEN"], py_kv.get("C_VECTOR_SHA256")) == \
                  (c_kv["SCORE_NUM"], c_kv["SCORE_DEN"], c_kv.get("C_VECTOR_SHA256"))
        all_ok &= ok
        rows.append((cid, desc, expected, py_v, c_v, "ok" if ok else "MISMATCH", py_r, c_r, py_t, c_t))
    with open(os.path.join(logdir, "controls_table.md"), "w") as fh:
        fh.write("| id | control | expected | python | C | result | python reason | C reason |\n")
        fh.write("|---|---|---|---|---|---|---|---|\n")
        for r in rows:
            fh.write("| %s | %s | %s | %s | %s | %s | %s | %s |\n" % (
                r[0], r[1], r[2], r[3], r[4], r[5], r[6][:110].replace("|", "/"), r[7][:110].replace("|", "/")))
    for r in rows:
        say("%-5s %-6s py=%-6s c=%-6s %-8s %s" % (r[0], r[2], r[3], r[4], r[5], r[1]))
    named = [r for r in rows if r[0].startswith("C")]
    check(all(r[5] == "ok" for r in named),
          f"C: {len(named)} named controls ({sum(r[2] == 'REJECT' for r in named)} must-reject, "
          f"{sum(r[2] == 'ACCEPT' for r in named)} must-accept): both verifiers give the expected verdict")
    rand = [r for r in rows if r[0].startswith("R")]
    check(all(r[5] == "ok" for r in rand),
          f"C: {len(rand)} random small differential controls: both verifiers match brute-force "
          f"overlap-integral score exactly and enforce the strict bound")
    return all_ok


HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    a = args_dict(sys.argv[1:])
    rng = random.Random(411)
    t0 = time.time()
    part_a(rng)
    kron_kv = read_kv(a["kron-out"])
    c_kv = read_kv(a["c-out"])
    doc, cs, score = part_b(a["cert"], kron_kv, c_kv, a.get("cvec"), rng)
    part_c(a["cert"], doc, cs, score, a["py"], a["cbin"], a["workdir"], a["logdir"], a["sha"])
    say(f"INFO  total {time.time() - t0:.1f}s")
    say("BRIDGE_AND_CONTROLS=" + ("PASS" if not FAILS else "FAIL (%d): %s" % (len(FAILS), "; ".join(FAILS))))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    sys.exit(main())
