# Independent Audit & Replay of `teorth/optimizationproblems#616` (`18a`: $C_{18} \ge 2$)

Independent third-party rebuild, semantic Lean `v4.36.0` audit, and zero-float exact Python verification of `[Iqb2026b]` (`C18LowerBound.lean`, `teorth/optimizationproblems#616`).

## Target Under Audit

- **Repository:** `abdulrahimiqbal/rsi-library`
- **Pinned commit:** `6a4908fa5b8da4376aa3f02be04abf5293d0f4fe`
- **File:** `examples/pfr_c18/C18LowerBound.lean` (`73,345` bytes)
- **Expected SHA-256:** `1adf77f73f511947ccb8cbdfa4c6196dad04c3e2e5de65702a356b3f8f703fa9`

## Audit Contents

- [`AuditBridge.lean`](AuditBridge.lean): Standalone zero-Mathlib Lean `4.36.0` (`Init`-only) audit importing `C18LowerBound` and proving from the exported definitions and `PFRC18.c18_quadratic_lower_bound` alone that:
  1. `Vec n` is in explicit `xor`-preserving bijection with `Fin n -> Bool` (`vadd` commutative, associative, `vadd x (vzero n) = x`, `vadd x x = vzero n`).
  2. `(allVecs n).length = 2 ^ n`, `(allVecs n).Nodup`, and every `v : Vec n` appears in `allVecs n` (exact cardinality without omission or overcounting).
  3. `sumset` matches $A + A$, `H.mem (vadd x c)` matches coset membership $x \in c + H$, and every nonempty `vadd`-closed subset forms a `Subspace n`.
  4. `AuditC18.pfr_asymptotic_lower_bound`: for every rational $p/q < 2$ (`0 < q`, `p < 2 * q`), every constant `C`, and every doubling threshold `K0`, there exist `n`, `A : Vec n -> Bool`, and `K >= K0` with `K0 * card A <= card (sumset A) <= K * card A` such that every subspace cover `T` with `card H.mem <= card A` satisfies `C * K ^ p < T.length ^ q`.
- [`verify_math.py`](verify_math.py): Zero-float pure Python standard-library verifier checking exact binomial parameters (`R_1 = 124,533` for `m = 5`, `R_1 = 372,317` for `m = 6`, perturbation ratios, halo bounds) plus an exhaustive check in $\mathbb{F}_2^{12}$ (`n_1 = 10`, `m = 2`, `R_1 = 3`).

## Reproduction Commands

```bash
COMMIT=6a4908fa5b8da4376aa3f02be04abf5293d0f4fe
curl -sSfL "https://raw.githubusercontent.com/abdulrahimiqbal/rsi-library/$COMMIT/examples/pfr_c18/C18LowerBound.lean" -o C18LowerBound.lean
shasum -a 256 C18LowerBound.lean
# 1adf77f73f511947ccb8cbdfa4c6196dad04c3e2e5de65702a356b3f8f703fa9  C18LowerBound.lean

elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true -o C18LowerBound.olean C18LowerBound.lean
LEAN_PATH=. elan run leanprover/lean4:v4.36.0 lean -DwarningAsError=true AuditBridge.lean
python3 verify_math.py
```

*AI disclosure:* Audit scripts and Lean bridge prepared with AI assistance and verified by Will Kirschenman (`@willk30`).
