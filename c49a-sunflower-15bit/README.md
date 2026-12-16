# Four states and 15-bit words for 49a

**Candidate lower bound for independent review.** The claim is that the Erdős-Szemerédi 3-sunflower-free capacity exceeds **1.57162506806634606505**. Write q for this decimal. For every sufficiently large n, there exists a family of more than q^n sets on n points with no three distinct members forming a sunflower. The [Lean theorem](Lean/Result.lean) proves both statements. The [audit](Lean/Audit.lean) restates them with separate definitions.

## Construction

Start a walk in state 0 or 1. At each step from i to j, choose one integer from file number 4i+j in [Replay](Replay) and write its 15 bits, low bit first. Finish in state 0 or 1. Prepend the starting bit and append the complement of the final bit. The resulting word represents a set on 15k+2 points for a walk of length k.

The matrix counts choices on each edge. Rows give sources and columns give destinations.

    M = [562  324  12  10]
        [507  361   0   0]
        [ 82   35   0   0]
        [140   64  41   2]

The upper left 2 × 2 block comes from a 17-point family with 1,754 members. The last row gives a walk 204 ways to go directly from state 3 back to either ordinary state. It can also move to state 2 or stay at state 3. The 16 files contain 2,140 edge choices. Files 6, 7, 10 and 11 are empty. Different edges may use the same word.

## Why it works

Three sets have equal pairwise intersections precisely when no coordinate has exactly two ones. Call such a triple compatible. Sort each triple of states and exclude just these six triples.

    002   003   011   013   112   113

The first bits of any compatible triple give an allowed triple of states. A finite check shows that compatible edge words from allowed source triples always reach allowed destination triples. If the destinations coincide, the three sources and the three words must also coincide.

At the end, only states 0 and 1 can occur. The rule excludes 011. The complemented last bits exclude 001. Thus the final states agree. Working backward shows that all three walks and all their choices agree. This also proves injectivity by taking two copies of one walk and one of a second walk with the same output.

## A short check of the 1.5715 target

Take v = (38, 37, 5, 8) as a column. Direct multiplication gives

    Mv − 881v = (6, 26, 6, 861).

All four entries are positive and 3143^15 < 881 × 2000^15. The counts of ways to finish in one step form the column (886, 868, 117, 204), which dominates v. Multiplying by M another k times gives at least 38 × 881^k walks from state 0. This proves a rate above 3143/2000 once the edge checks pass.

## Growth

The family size is the sum of the four entries of the upper left 2 × 2 block of M^k. The [integer vector](Lean/Vector.lean) gives a positive v and a rational r with Mv ≥ rv and r > q^15. Every state can reach an ordinary state in one step. The [growth proof](Lean/Growth.lean) uses this fact to bound the walk counts from below and then extends the bound to all sufficiently large dimensions.

The exact calculation places the rate for this graph strictly between 1.57162506806634606505 and 1.57162506806634606506. The upper endpoint applies only to this construction. The capacity could be higher.

## Replay

For an independent check, start with the 16 numbered text files in [Replay](Replay). Count ordered triples of compatible words for each ordered triple of edge lists, including repeated words. Check the state rule above and compute the 15th root of the spectral radius of M. You can then compare your counts with [counts.txt](Replay/counts.txt).

1. From the extracted directory, check the files with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.
2. Run `python3 -B Replay/verify.py` with Python 3.9 or later. It needs only the standard library. It recomputes the 4,096 ordered counts, checks the state rules and growth inequalities, reconstructs the Lean trees and runs eight negative controls.
3. For that check plus two C++17 counters, run `sh Replay/replay.sh`. [One](Replay/direct.cpp) reads the highest bits first. [The other](Replay/pairs.cpp) enumerates the possible third words for each pair. All three counters must reproduce [counts.txt](Replay/counts.txt) exactly. Each row gives three edge numbers followed by the count, including repeated choices.
4. From [Lean](Lean), run `lake env sh replay.sh` with Lean 4.36.0 and the pinned Mathlib dependencies installed. With LEAN_PATH already set to those dependencies, run `sh replay.sh`. The script builds the local proof files from source. [Check.lean](Lean/Check.lean) uses kernel reduction on the trees. The proof does not read the external counts.

See [sources and licenses](SOURCES.md) for the earlier work and the changes here.
