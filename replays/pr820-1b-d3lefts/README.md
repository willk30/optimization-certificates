# Minimum overlap, 1b

This Lean replay uses [Devin Wright's 54,784 heights](https://github.com/d3lefts/d3lefts/tree/4d1273ae170b561c7a73459dd86e2041c01b7570/research/erdos-minimum-overlap/2026-12-14) from [#820](https://github.com/teorth/optimizationproblems/pull/820). The theorem `Replay1b.recover` in `NWStatement.lean` gives an admissible witness, bounds its overlap for every real shift and proves that the continuous infimum is strictly below 0.380854886983904869. The exact upper bound is

    13224609047320360530555638926897635 / 34723485241451659765797694201659392

The proof makes no optimality claim. The unique maximizing shift for this witness comes from a separate exact calculation.

## Replay

Use Lean 4.36.0 with the pinned Mathlib dependencies. From the extracted directory, check the files before fetching dependencies. The script builds the 14 modules in dependency order in a temporary directory. It checks the axiom list for the combined theorem. If you already have the matching dependencies on LEAN_PATH, run `sh replay.sh` directly.

    shasum -a 256 -c SHA256SUMS
    lake exe cache get
    lake env sh replay.sh

To check the link to the original JSON, regenerate the four data modules in a separate directory and compare them. Lean checks the encoded data directly.

    temp=$(mktemp -d)
    python3 gen_lean.py witness/best_54784.json "$temp"
    for f in Data Pairs Conv Main; do cmp "$temp/$f.lean" "SpikeErdos36/$f.lean" || exit 1; done

## Credit and scope

[Ethan Nathaniel Lee's v1.3.0 archive](https://doi.org/10.5281/zenodo.25204220) supplies the generator, project settings, constant proof and [J. P. Samar's general framework](https://github.com/jsamar/erdos36-upper-bound-lean4/tree/57b2c92af632a1754383cea0808d40269a74fb44). The original module names remain intact. The four generated modules now encode Wright's data. The statement, replay script and this guide accompany the new proof. See the witness lineage and retained license notices. The historical challenge template mentioned in the upstream notices plays no role in this proof and is omitted.
