#!/usr/bin/env python3
"""Export cert_w2.bin (C91FRT01, 96 states) into Lean 4.36 module C91/CertW2Data.lean."""

import array
import struct
import sys

CERT_MAGIC = 0x4339314652543031
INF_VAL = 99
ENC_OFFSET = 20
ENC_INF = 63


def pack_side(arr, bits, w):
    res = 0
    for k in range(1, w + 1):
        val = arr[k]
        enc = ENC_INF if val == INF_VAL else (val + ENC_OFFSET)
        res = (res << 6) | enc
    return (res << w) | bits


def unpack_side(word, w):
    mask = (1 << w) - 1
    bits = word & mask
    t = word >> w
    arr = [0] * (w + 1)
    for k in range(w, 0, -1):
        enc = t & 63
        t >>= 6
        arr[k] = INF_VAL if enc == ENC_INF else (enc - ENC_OFFSET)
    return arr, bits


def canon_key(R, C, xb, yb, w):
    mask = (1 << w) - 1
    r0, c0 = pack_side(R, xb, w), pack_side(C, yb, w)
    r1, c1 = pack_side(R, xb ^ mask, w), pack_side(C, yb ^ mask, w)
    return min((r0, c0), (r1, c1), (c0, r0), (c1, r1))


def step_dir(R_in, C_in, xb_in, yb_in, direction, new_bit, w):
    R, C = (R_in, C_in) if direction == 0 else (C_in, R_in)
    xb, yb = (xb_in, yb_in) if direction == 0 else (yb_in, xb_in)
    nR = [INF_VAL] * (w + 1)
    nR[w] = INF_VAL if R[w] == INF_VAL else R[w] + 1
    for k in range(w - 1, -1, -1):
        yk = (yb >> k) & 1
        sub = 0 if new_bit == yk else 1
        v = INF_VAL if R[k] == INF_VAL else R[k] + 1
        if nR[k + 1] != INF_VAL and nR[k + 1] + 1 < v:
            v = nR[k + 1] + 1
        if R[k + 1] != INF_VAL and R[k + 1] + sub < v:
            v = R[k + 1] + sub
        nR[k] = v
    d0 = nR[0]
    Rn = [0] + [INF_VAL if nR[k] == INF_VAL else nR[k] - d0 for k in range(1, w + 1)]
    Cn = [0, -d0] + [INF_VAL if C[k - 1] == INF_VAL else C[k - 1] - d0 for k in range(2, w + 1)]
    mask = (1 << w) - 1
    nxb = ((xb << 1) | new_bit) & mask
    return (canon_key(Rn, Cn, nxb, yb, w) if direction == 0 else canon_key(Cn, Rn, yb, nxb, w))


def main():
    cert_path = sys.argv[1] if len(sys.argv) > 1 else "results/cert_w2.bin"
    out_path = sys.argv[2] if len(sys.argv) > 2 else "lean/C91/CertW2Data.lean"
    with open(cert_path, "rb") as f:
        magic, w, Cmax, K_bal, N_closed, S, gap = struct.unpack("<QiiiIqq", f.read(40))
        assert magic == CERT_MAGIC and w == 2
        keys_buf = f.read(16 * N_closed)
        pi_buf = f.read(N_closed)
        v = array.array("i")
        v.fromfile(f, N_closed)

    keys = [struct.unpack_from("<QQ", keys_buf, 16 * i) for i in range(N_closed)]
    idx_map = {keys[i]: i for i in range(N_closed)}
    v_max = max(v)
    assert min(v) == 0

    lines = [
        "namespace C91",
        "",
        "structure W2Row where",
        "  keyLo : Nat",
        "  keyHi : Nat",
        "  pi : Bool",
        "  v : Int",
        "  n0 : Nat",
        "  n1 : Nat",
        "deriving DecidableEq",
        "",
        f"def w2S : Int := {S}",
        f"def w2Gap : Int := {gap}",
        f"def w2VMax : Int := {v_max}",
        "",
        "def certW2Rows : List W2Row := [",
    ]

    for i in range(N_closed):
        lo, hi = keys[i]
        R, xb = unpack_side(lo, w)
        C, yb = unpack_side(hi, w)
        act = pi_buf[i]
        k0 = step_dir(R, C, xb, yb, act, 0, w)
        k1 = step_dir(R, C, xb, yb, act, 1, w)
        n0, n1 = idx_map[k0], idx_map[k1]
        sep = "," if i + 1 < N_closed else ""
        lines.append(
            f"  {{ keyLo := {lo}, keyHi := {hi}, pi := {'true' if act else 'false'}, "
            f"v := {v[i]}, n0 := {n0}, n1 := {n1} }}{sep}"
        )

    lines.extend(["]", "", "end C91", ""])
    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"Wrote {out_path}: N={N_closed}, S={S}, gap={gap}, v_max={v_max}")


if __name__ == "__main__":
    main()
