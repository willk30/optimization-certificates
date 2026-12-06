#!/usr/bin/env python3
"""Independent raw bitstring & O(n^2) Levenshtein DP audit for L-Frontier certificates (pure stdlib)."""

import argparse
import array
import math
import random
import statistics
import struct

INF_VAL = 99
ENC_OFFSET = 20
ENC_INF = 63
CERT_MAGIC = 0x4339314652543031


def pack_side(arr, bits, w):
    res = 0
    for k in range(1, w + 1):
        val = arr[k]
        if val == INF_VAL:
            enc = ENC_INF
        else:
            assert -ENC_OFFSET <= val <= (62 - ENC_OFFSET), f"Out of range val={val}"
            enc = val + ENC_OFFSET
        res = (res << 6) | enc
    return (res << w) | bits


def canon_and_is_swapped(R, C, xb, yb, w):
    mask = (1 << w) - 1
    r0 = pack_side(R, xb, w)
    c0 = pack_side(C, yb, w)
    r1 = pack_side(R, xb ^ mask, w)
    c1 = pack_side(C, yb ^ mask, w)

    cands = [
        (r0, c0, False),
        (r1, c1, False),
        (c0, r0, True),
        (c1, r1, True),
    ]
    best = cands[0]
    for cand in cands[1:]:
        if (cand[0], cand[1]) < (best[0], best[1]):
            best = cand
    return (best[0], best[1]), best[2]


def load_cert(path):
    with open(path, "rb") as f:
        hdr_bytes = f.read(40)
        magic, w, Cmax, K_bal, N_closed, S, gap = struct.unpack("<QiiiIqq", hdr_bytes)
        assert magic == CERT_MAGIC, f"Bad magic: {hex(magic)}"
        keys_buf = f.read(16 * N_closed)
        pi_arr = f.read(N_closed)
        v_arr = array.array("i")
        v_arr.fromfile(f, N_closed)
        assert f.read(1) == b"", "Trailing bytes in cert file"
    assert len(keys_buf) == 16 * N_closed and len(pi_arr) == N_closed and len(v_arr) == N_closed
    lookup = {}
    for idx in range(N_closed):
        lo, hi = struct.unpack_from("<QQ", keys_buf, 16 * idx)
        lookup[(lo, hi)] = pi_arr[idx]
    return w, Cmax, K_bal, N_closed, S, gap, lookup


def raw_step_X(R, C, xb, yb, x, w, Cmax):
    nR = [INF_VAL] * (w + 1)
    nR[w] = INF_VAL if R[w] == INF_VAL else R[w] + 1
    for k in range(w - 1, -1, -1):
        yk = (yb >> k) & 1
        sub = 0 if x == yk else 1
        v = INF_VAL if R[k] == INF_VAL else R[k] + 1
        if nR[k + 1] != INF_VAL and nR[k + 1] + 1 < v:
            v = nR[k + 1] + 1
        if R[k + 1] != INF_VAL and R[k + 1] + sub < v:
            v = R[k + 1] + sub
        nR[k] = v
    d0 = nR[0]
    assert d0 != INF_VAL
    R_new = [0] + [INF_VAL if nR[k] == INF_VAL else nR[k] - d0 for k in range(1, w + 1)]
    C_new = [0, -d0] + [INF_VAL if C[k - 1] == INF_VAL else C[k - 1] - d0 for k in range(2, w + 1)]
    if Cmax < INF_VAL:
        mn = min([0] + [v for v in R_new[1:] if v != INF_VAL] + [v for v in C_new[1:] if v != INF_VAL])
        for k in range(1, w + 1):
            if R_new[k] != INF_VAL and R_new[k] - mn > Cmax:
                R_new[k] = INF_VAL
            if C_new[k] != INF_VAL and C_new[k] - mn > Cmax:
                C_new[k] = INF_VAL
    mask = (1 << w) - 1
    nxb = ((xb << 1) | x) & mask
    return d0, R_new, C_new, nxb, yb


def raw_step_Y(R, C, xb, yb, y, w, Cmax):
    d0, C_new, R_new, nyb, nxb = raw_step_X(C, R, yb, xb, y, w, Cmax)
    return d0, R_new, C_new, nxb, nyb


def exact_edit_dp_table(X, Y):
    """Return full (nx+1) x (ny+1) exact Levenshtein DP matrix (0-indexed strings X, Y)."""
    nx, ny = len(X), len(Y)
    dp = [[0] * (ny + 1) for _ in range(nx + 1)]
    for i in range(nx + 1):
        dp[i][0] = i
    for j in range(ny + 1):
        dp[0][j] = j
    for i in range(1, nx + 1):
        xi = X[i - 1]
        row = dp[i]
        prev = dp[i - 1]
        for j in range(1, ny + 1):
            sub = prev[j - 1] + (0 if xi == Y[j - 1] else 1)
            ins = row[j - 1] + 1
            dele = prev[j] + 1
            m = sub if sub < ins else ins
            row[j] = m if m < dele else dele
    return dp


def audit_exact(cert_path, num_pairs=200, steps_per_pair=200, num_streams=10, stream_steps=200000):
    w, Cmax, K_bal, N_closed, S, gap, lookup = load_cert(cert_path)
    cert_ub = gap / S
    print(f"Loaded {cert_path}: w={w}, Cmax={Cmax}, K_bal={K_bal}, N_closed={N_closed}, UB={cert_ub:.9f}")

    rng = random.Random(20261205)
    total_steps = 0
    uninit_guard_ok = True
    corner_violations = 0
    leg_violations = 0
    exact_matches = 0
    min_slack = 10**9

    for pair_idx in range(num_pairs):
        X = [rng.getrandbits(1) for _ in range(steps_per_pair + 5)]
        Y = [rng.getrandbits(1) for _ in range(steps_per_pair + 5)]
        dp = exact_edit_dp_table(X, Y)

        i, j = 0, 0
        B = 0
        R = [0] + [INF_VAL] * w
        C = [0] + [INF_VAL] * w
        xb, yb = 0, 0

        for step in range(steps_per_pair):
            ck, swapped = canon_and_is_swapped(R, C, xb, yb, w)
            assert ck in lookup, f"Pair {pair_idx} step {step}: state not closed in cert!"
            pi_canon = lookup[ck]
            act = (1 - pi_canon) if swapped else pi_canon

            if act == 0:
                bit = X[i]
                d0, R, C, xb, yb = raw_step_X(R, C, xb, yb, bit, w, Cmax)
                i += 1
            else:
                bit = Y[j]
                d0, R, C, xb, yb = raw_step_Y(R, C, xb, yb, bit, w, Cmax)
                j += 1
            B += d0
            total_steps += 1

            exact_corner = dp[i][j]
            if B < exact_corner:
                corner_violations += 1
            if B == exact_corner:
                exact_matches += 1
            slack = B - exact_corner
            if slack < min_slack:
                min_slack = slack

            for k in range(1, w + 1):
                if R[k] != INF_VAL:
                    if k > j:
                        uninit_guard_ok = False
                    elif B + R[k] < dp[i][j - k]:
                        leg_violations += 1
                if C[k] != INF_VAL:
                    if k > i:
                        uninit_guard_ok = False
                    elif B + C[k] < dp[i - k][j]:
                        leg_violations += 1

    print(
        f"Exact DP audit ({num_pairs} pairs x {steps_per_pair} steps = {total_steps} steps): "
        f"corner_violations={corner_violations}, leg_violations={leg_violations}, "
        f"uninit_guard_ok={uninit_guard_ok}, min_slack={min_slack}, exact_corner_hits={exact_matches}"
    )
    assert corner_violations == 0 and leg_violations == 0 and uninit_guard_ok

    stream_rates = []
    for _ in range(num_streams):
        B = 0
        R = [0] + [INF_VAL] * w
        C = [0] + [INF_VAL] * w
        xb, yb = 0, 0
        for _ in range(stream_steps):
            ck, swapped = canon_and_is_swapped(R, C, xb, yb, w)
            pi_canon = lookup[ck]
            act = (1 - pi_canon) if swapped else pi_canon
            bit = rng.getrandbits(1)
            if act == 0:
                d0, R, C, xb, yb = raw_step_X(R, C, xb, yb, bit, w, Cmax)
            else:
                d0, R, C, xb, yb = raw_step_Y(R, C, xb, yb, bit, w, Cmax)
            B += d0
        stream_rates.append(2.0 * B / stream_steps)

    mean_rate = statistics.mean(stream_rates)
    sd_rate = statistics.stdev(stream_rates) / math.sqrt(num_streams)
    print(
        f"Long-stream audit ({num_streams} x {stream_steps:,} steps = {num_streams * stream_steps:,} total): "
        f"mean={mean_rate:.6f} +- {sd_rate:.6f} vs certified_UB={cert_ub:.6f} "
        f"(z={(mean_rate - cert_ub) / sd_rate:+.2f})"
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", help="Path to cert .bin")
    ap.add_argument("--pairs", type=int, default=200)
    ap.add_argument("--pair-steps", type=int, default=200)
    ap.add_argument("--streams", type=int, default=10)
    ap.add_argument("--stream-steps", type=int, default=200000)
    args = ap.parse_args()
    audit_exact(args.cert, args.pairs, args.pair_steps, args.streams, args.stream_steps)
