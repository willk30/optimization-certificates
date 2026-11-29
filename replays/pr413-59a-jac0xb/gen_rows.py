#!/usr/bin/env python3
"""Generate an independent certificate table (my own lower bounds) in the row format consumed by
upstream checkCert: row d (d=1..N) lists b_{d,j} for j=0..floor(d/2), with
b = floor(scale * |h_{j,d-j}| * r^d) computed exactly via isqrt from MY recurrence (verify_stdlib).
Usage: python3 -I gen_rows.py L T N r_num r_den scale  > rows.txt   (prints a Lean list literal)"""
import importlib.util, os, sys
from math import isqrt
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("vs", os.path.join(HERE, "verify_stdlib.py"))
vs = importlib.util.module_from_spec(spec); spec.loader.exec_module(vs)
L, T, N, rn, rd, scale = map(int, sys.argv[1:7])
g, D = vs.herglotz_coeffs(L, T, N)
B = vs.gn2(D)
rows, total = [], 0
for d in range(1, N + 1):
    row = []
    for j in range(d // 2 + 1):
        A = vs.gn2(g[(j, d - j)])          # |h|^2 = A / B^d
        b = isqrt((A * scale * scale * rn ** (2 * d)) // (B ** d * rd ** (2 * d)))
        row.append(b)
        total += b if 2 * j == d else 2 * b
    rows.append(row)
sys.stderr.write(f"total={total} scale={scale} total>scale={total > scale}\n")
print("[" + ",\n ".join("[" + ", ".join(map(str, r)) + "]" for r in rows) + "]")
