# Minimum overlap, lower bound

[Sonny's proof for #826](https://github.com/SonnyChecksIn/erdos36-lower-bound-lean4/tree/541485f1ebd6949154028d19616519ffb6988150) rounds its lower bound down to 0.3806364264. The same certificate data support a little more precision. The smallest scalar endpoint occurs at H = 0 on Leaf0 and equals

    4017736094050463 / 10555311617942400

The endpoint exceeds the posted value by about 0.00000000002449. This is extra precision in the existing certificate. It does not establish the optimum.

## Quick check

Run from the root of the pinned source tree, with the extracted supplement in a separate directory. Change the path to the supplement as needed.

    extra=/path/to/1b-826-endpoint
    (cd "$extra" && shasum -a 256 -c SHA256SUMS)
    python3 "$extra/verify.py" .

The Python check uses the standard library. It checks the 16 source hashes, rebuilds each cut in vertex coordinates and projects onto the odd and even subspaces. It unpacks the factors and computes each dot product with ordinary integers. It also checks strict diagonal dominance, each rational endpoint and coverage of the interval [0, 1/2]. Lean handles the analytic argument and the remaining range.

## Formal replay

Build the original Solution in its pinned environment. Run the supplement from the same directory. The large matrix proofs take most of the time.

    lake exe cache get
    lake build Solution
    lake env sh "$extra/replay.sh"

The script uses a temporary output directory. Restate imports Solution and applies its four theorems to fresh definitions. The exact variant imports the existing certificates and uses a separate copy of the scalar test at the stated fraction. TightEndpoints checks both endpoints of every interval. TightReject tests the next numerator at the same denominator. TightResult treats every positive N and the liminf.

Run the original and alternative theorems in separate Lean processes as the script does. Several auxiliary names overlap. Neither proof imports the upstream Challenge template.

## Credits

This supplement adapts Sonny's formalization, which builds on J. P. Samar's work. The Lean changes propagate the exact target through the scalar checks, soundness proof, interval assembly and final theorems. The matrix certificates and dual weights come directly from the pinned project. See LICENSE and NOTICE.
