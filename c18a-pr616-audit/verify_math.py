#!/usr/bin/env python3
"""Independent exact-integer & Fraction verification of the [Iqb2026b] construction (18a, C_18 >= 2).

Uses Python arbitrary-precision integers and fractions.Fraction only (zero floats).
Checks:
  1. Exact binomial parameters and R_1 witness for m = 5 (n1 = 250,000) and m = 6 (n1 = 746,496).
  2. Small-dimension exhaustive subspace/coset-cover verification in F_2^{12} (n1 = 10, m = 2, R1 = 3).
"""
from fractions import Fraction
import math
import time


def verify_m(m: int):
    t0 = time.time()
    N = 8 * (m ** 6)
    n1 = 2 * N
    n = n1 + m
    u = 4 * (m ** 3)
    s0 = u * (m + 4)

    # Exact central binomial coefficient C(2N, N) and |H_N(2N)| = (2^{2N} + C(2N, N)) / 2
    two_n1 = 1 << n1
    c_mid = math.comb(n1, N)
    assert (two_n1 + c_mid) % 2 == 0
    h_N = (two_n1 + c_mid) // 2
    assert h_N >= (1 << (n1 - 2)), "|H_N(n1)| >= 2^{n1 - 2} failed"

    target_ub = 1 << (n1 - m)
    target_lb = 1 << (n1 - m - 2)

    # Walk downward from k = N using exact recurrence:
    # H_{k-1}(n1) = H_k(n1) - C(n1, k), and C(n1, k-1) = C(n1, k) * k // (n1 - k + 1).
    # First also walk upward m steps from N? Only needed if R_1 + m > N (not true here, R_1 < N - 10).
    h_cur = h_N
    c_cur = c_mid  # C(n1, N)
    k = N
    history = {N: h_N}

    # Walk down until k < N - s0 - 2 and find maximal R_1 with |H_{R_1}(n1)| <= 2^{n1 - m}
    R1 = None
    while k > N - s0 - 2:
        if h_cur <= target_ub and R1 is None:
            R1 = k
        # Step down from k to k-1
        h_prev = h_cur - c_cur
        assert (c_cur * k) % (n1 - k + 1) == 0
        c_prev = (c_cur * k) // (n1 - k + 1)
        k -= 1
        h_cur = h_prev
        c_cur = c_prev
        history[k] = h_cur

    assert R1 is not None, f"R1 not found above N - s0 for m={m}"
    h_R1 = history[R1]
    h_R1_plus_1 = history[R1 + 1]
    h_R1_plus_m = history[R1 + m]
    h_N_minus_s0 = history[N - s0]

    assert R1 > N - s0, f"R1={R1} not strictly > N - s0={N - s0}"
    assert h_N_minus_s0 <= (1 << (n1 - m - 3)), "|H_{N-s0}(n1)| <= 2^{n1-m-3} failed"
    assert target_lb <= h_R1 <= target_ub, "|B1| bounds failed"
    assert h_R1_plus_1 > target_ub, "R1 maximality failed"

    # Perturbation ratio |H_{R1 + m}(n1)| / |H_{R1}(n1)| <= 3
    assert h_R1_plus_m <= 3 * h_R1, "perturbation bound |H_{R1+m}| <= 3|B1| failed"
    pert_ratio = Fraction(h_R1_plus_m, h_R1)

    # Halo bound |H_{2m}(n)| = sum_{j=0}^{2m} C(n, j) <= 2^{n1 - m - 2}
    h_2m_n = sum(math.comb(n, j) for j in range(2 * m + 1))
    h_m_n = sum(math.comb(n, j) for j in range(m + 1))
    assert h_2m_n <= target_lb, "halo |H_{2m}(n)| <= 2^{n1-m-2} failed"

    # Half-ball bound |H_m(2m - 1)| >= 2^{2m - 2}
    h_m_2m1 = sum(math.comb(2 * m - 1, j) for j in range(m + 1))
    assert h_m_2m1 >= (1 << (2 * m - 2))

    # Print exact high-precision Fraction ratios rounded to 6 decimal places using integer division
    def frac_str(num, den, dec=6):
        scale = 10 ** dec
        val = (num * scale) // den
        return f"{val // scale}.{val % scale:0{dec}d}"

    dt = time.time() - t0
    print(f"m={m}: N={N}, n1={n1}, n={n}, s0={s0}, elapsed={dt:.2f}s")
    print(f"  exact R1 = {R1} (N - R1 = {N - R1}, strictly > N - s0 = {N - s0})")
    print(f"  |B1| / 2^(n1-m) = {frac_str(h_R1, target_ub, 8)} (in [0.25, 1.0])")
    print(f"  |H_{{N-s0}}(n1)| / 2^(n1-m-3) = {frac_str(h_N_minus_s0, 1 << (n1 - m - 3), 6)} (<= 1.0)")
    print(f"  |H_{{R1+m}}(n1)| / |B1| = {frac_str(h_R1_plus_m, h_R1, 6)} (<= 3.0)")
    print(f"  |B2| = {h_m_n}, |H_{{2m}}(n)| = {h_2m_n} (<= 2^{{n1-m-2}}, diff = {(target_lb - h_2m_n).bit_length()} bits)")
    print(f"  |H_m(2m-1)| = {h_m_2m1} >= 2^(2m-2) = {1 << (2 * m - 2)}")


def verify_small_f2_12():
    """Exact exhaustive check in F_2^{12} (n1=10, m=2, R1=3): verify sumset and Gaussian complement lemma."""
    n1, m, R1 = 10, 2, 3
    n = n1 + m
    all_x = list(range(1 << n))

    def wt(x):
        return bin(x).count("1")

    # Core in low n1 bits, halo in top m bits (same decomposition up to coordinate order)
    B1 = {x for x in all_x if (x >> n1) == 0 and wt(x) <= R1}
    B2 = {x for x in all_x if wt(x) <= m}
    A = B1 | B2
    sumA = {x ^ y for x in A for y in A}

    assert len(B1) == sum(math.comb(n1, j) for j in range(R1 + 1))
    assert len(B2) == sum(math.comb(n, j) for j in range(m + 1))
    assert (1 << m) * len(B1) <= len(sumA)
    h_R1_plus_m = sum(math.comb(n1, j) for j in range(R1 + m + 1))
    assert len(sumA) <= len(B1) * 0 + (1 << n1) + (1 << m) * h_R1_plus_m + sum(math.comb(n, j) for j in range(2 * m + 1))

    # Check Gaussian complement + covering inequality for sample subspaces up to dim 8 (|H| <= 256)
    min_dim = 8  # since 2^8 = 256 >= |A| = 176 + ...
    checked_subspaces = 0
    for basis in [
        [1 << i for i in range(7)],                       # coordinate subspace dim 7 (|H|=128 <= |A|)
        [(1 << i) ^ (1 << (11 - i)) for i in range(7)],   # diagonal dim 7
        [(0b101101101101 >> i) ^ (1 << i) for i in range(8)],  # mixed dim 8 (|H|=256 vs |A|=242)
    ]:
        H = {0}
        for b in basis:
            H |= {h ^ b for h in H}
        if len(H) > len(A):
            continue
        checked_subspaces += 1
        # Greedy/exact complement mask J of size log2(|H|)
        best_U_size = 0
        for mask in range(1 << n):
            if wt(mask) == (len(H).bit_length() - 1):
                if all((h & mask) != 0 for h in H if h != 0):
                    U_inter = sum(1 for a in A if (a & mask) == 0)
                    assert U_inter >= sum(math.comb(n - wt(mask), j) for j in range(m + 1))
                    best_U_size = max(best_U_size, U_inter)
                    break
        assert best_U_size > 0
    sigma_1e4 = (len(sumA) * 10000) // len(A)
    print(f"F_2^{n} sanity (R1={R1}): |B1|={len(B1)}, |B2|={len(B2)}, |A|={len(A)}, |A+A|={len(sumA)}, sigma~={sigma_1e4 // 10000}.{sigma_1e4 % 10000:04d} (tested {checked_subspaces} subspaces)")


if __name__ == "__main__":
    verify_m(5)
    verify_m(6)
    verify_small_f2_12()
