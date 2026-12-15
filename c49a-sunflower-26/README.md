# 49a. A 26-state construction for sunflower-free families

The construction gives **$C_{49} > 1.57059538467948451354$**. The [Lean theorem](Walk49/Result.lean) also gives more than $1.57059538467948451354^n$ sets for every sufficiently large $n$. The [restatement](Walk49/Audit.lean) checks the bound against fresh definitions of a sunflower-free family and its growth rate.

An integer program found a list of 3,005 words for the edge from state 2 to state 0. It adds 315 words to Manan Gupta's list and removes 54. All other lists agree with the 26-state construction using his exchange.

## Replay the integer checks

Start in this directory with Python 3.9 or later and a C++17 compiler. Keep Python assertions enabled.

    shasum -a 256 -c SHA256SUMS
    sh Replay49/replay.sh
    python3 -B Walk49/compare_words.py

The C++ and Python counters work from opposite ends of each mask. They compare all 21,952 ordered label triples. The checker then tests the state transitions, the rate and deliberately broken inputs. The last command expands 1,550 Cartesian products and compares all 1,347,397 edge-word pairs in the Lean data with the raw lists.

| States | Edges | Strict lower bound |
| --- | --- | --- |
| 4 | 12 | 1.57059529690612095756 |
| 20 | 79 | 1.57059538467948437542 |
| 26 | 100 | 1.57059538467948451354 |

The smaller graphs use the same lists. The [history check](Replay49/history.py) reconstructs the original four-state result and Gupta's exchange and checks both sets of 1,728 counts against their published hashes.

## Replay the Lean proof

Use Lean 4.36.0 and the Mathlib revision in [lakefile.toml](Walk49/lakefile.toml). From this directory run

    cd Walk49
    lake exe cache get
    lake env sh replay.sh

With those dependencies already on `LEAN_PATH`, run `sh replay.sh` from `Walk49`. The script compiles all 43 modules into a fresh directory and checks the axiom lists of five key theorems. It runs one module at a time by default. On a machine with ample memory, `PARALLEL=3 JOBS=2` enables concurrent checks.

Lean proves the 26-state lower bound using kernel reduction. The [proof notes](PROOF.md) describe which additional checks run outside Lean.

## The limit on one edge

[The matching certificate](Replay49/matching.txt) proves that 3,005 is the maximum size of this list with the other eleven four-state edges fixed, the same endpoint bits, and the requirement that compatible accepted triples of walks be identical. This separate integer check leaves open changes on several edges and other constructions. See the [argument](PROOF.md#one-edge-upper-bound).

## Construction and credit

Will Kirschenman's [four-state construction](https://github.com/teorth/optimizationproblems/pull/807#issuecomment-7706120108) builds on G. Du's block, Mitchel Fultz's chain, Manan Gupta's port optimization and Shlok Bendkule's two-block extension. Kirschenman's 26-state graph retains the four-state transitions and adds paths that leave state 3 and return.

Gupta [independently replayed the four-state lists](https://github.com/teorth/optimizationproblems/pull/807#issuecomment-7722491713) and [improved the return edge](https://github.com/teorth/optimizationproblems/pull/807#issuecomment-7724114513). His [data and checks](https://github.com/mnn31/sunflower-49a/tree/954c719eb452321693cf3fe1ac310fe69dcd211e/collab/bound-r4) use label 4. The same edge uses list 5 in [this graph](Replay49/edges26.txt). The state numbers agree.

The four files in [Walk49/C49a](Walk49/C49a) come unchanged from [Gupta's Lean development](https://github.com/mnn31/sunflower-49a/tree/be47d47aee7f50af90993df0ef80125a697b6db7/lean), which adapts earlier work by Du and Fultz. The walk, data and growth modules extend that proof. The Lean adaptation retains the [CC BY-NC-SA 4.0 license](Walk49/LICENSE). See also the [data notice](Replay49/Gupta-NOTICE.txt).
