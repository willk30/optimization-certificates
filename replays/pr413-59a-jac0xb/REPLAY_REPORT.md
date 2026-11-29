# Independent replay of teorth/optimizationproblems PR #413

**Target:** `[Jac2026]` by `@Jac0xb`: $C_{59} = K_2 < 302825279490987594822/10^{21} = 0.302825279490987594822^*$, plus a compact $K_2 < 0.3028252794909876$. Both come from the bidegree-(1,1) Herglotz/Schur family $U=(1+z)(1-w)$, $V=1+zw$, $P=LU+iTV$, $Q=LV+iTU$, $f_S=(SQ-P)/(SQ+P)$, with a Lean 4 formalization.
**PR head:** `9467026f871382f7c1adabd732c0d9b47203c700` (README.md, constants/59a.md only)
**Upstream Lean repo:** `Jac0xb/c59a-bidisc-bohr-lean` @ `cc352bb1933f15db0ffee7ba0632c93d5b154bb2`
**Date:** 2026-11-28. **Machine:** macOS arm64, Python 3.9.6 stdlib, Apple clang + GMP (Homebrew), Lean 4.33.1, Mathlib v4.33.1 (`0df444a3`).
**Re-run everything:** `./replay.sh` (about 21 s with the Mathlib cache; log in `replay.log`). It ends with `REPLAY COMPLETE: HOLDS`.

## Verdict: **HOLDS**

- Both bounds hold in exact arithmetic, checked by two independent verifiers written in different languages with different algorithms.
- All 22 required negative controls are rejected.
- The upstream Lean theorems build and depend only on `[propext, Classical.choice, Quot.sound]`. The kernel also accepts the upstream checker run on certificate tables that I generated myself.
- I found no discrepancy. The caveats at the end do not block the result.

---

## Layer 1: clean-room exact replay (written before reading any upstream code)

I wrote both verifiers from the spec in the task brief alone. The upstream repo was cloned in the background but not opened until Layer 1 was finished and passing.

### `verify_stdlib.py`: pure stdlib, `python3 -I`, zero floats

**(a) Herglotz and Schur property: proved symbolically.**
- I built $P$ and $Q$ as polynomials over $\mathbb{Z}$ in $x_1, y_1, x_2, y_2, L, T, S$, where $z = x_1 + iy_1$ and $w = x_2 + iy_2$. Two identities then hold exactly:
  - $4\,\mathrm{Re}(\bar Q P) = 2(L^2+T^2)\big((1-|z|^2)|1-w|^2 + (1-|w|^2)|1+z|^2\big)$
  - $|SQ+P|^2 - |SQ-P|^2 = 4S\,\mathrm{Re}(\bar Q P)$
- On $\mathbb{D}^2$, the bracket is positive because $|1-w| > 0$ when $|w| < 1$. So $\mathrm{Re}(P/Q) > 0$.
- Hence for every $S > 0$: $SQ + P \neq 0$ and $|f_S| < 1$, so $f_S$ is holomorphic and Schur on $\mathbb{D}^2$.
- An exact check at points of a rational grid in $\mathbb{D}^2$ also confirms $|f_S| < 1$ there.

**(b) Herglotz coefficients of $h = P/Q$.**
- I used a Gaussian-integer recurrence for $g_{jk} = h_{jk}(L+iT)^{j+k}$.
- Exactly $h_{00} = P_{00}/Q_{00} = 1$, and $|h_{10}| = |h_{01}| = 1$.
- As a separate check, I recomputed $Q \cdot H$ and confirmed it equals $P$ exactly through degree $N$.

**(c) The explicit finite Schur function $f_S$**, expanded by direct Gaussian-integer division at $S = 10^{25}$ and $S = 10^{20}$.

All bounds below are certified two-sided brackets from `isqrt` lower and upper bounds:

| Case | Sum checked | Exact margin bracket (sum − 1) |
|---|---|---|
| Herglotz, main, $N=56$ | $\sum_{1\le j+k\le56}\lvert h_{jk}\rvert r^{j+k}$ | $[+8.738645283283\text{e-}22,\ +8.738645283283\text{e-}22]$ (scale $10^{60}$) |
| Herglotz, compact, $N=44$ | $\sum_{1\le j+k\le44}$ | $+2.729095984069\text{e-}17$ |
| Finite Schur, main, $S=10^{25}$, $N=56$ | $\sum_{0\le j+k\le56}\lvert f_{S,jk}\rvert r^{j+k}$ | $+1.747387758500\text{e-}46$ (scale $10^{100}$) |
| Finite Schur, compact, $S=10^{20}$, $N=44$ | $\sum_{0\le j+k\le44}$ | $+5.454778986574\text{e-}37$ |

A finite sum of nonnegative terms that exceeds 1, for a Schur $f$, gives $K_2 < r$ strictly, because the partial sum is continuous in $r$. So the explicit $S = 10^{25}$ function proves the main bound **without any limiting argument**.

**Where the family's limit sits.** For the main $(L, T)$ I bracketed the root of the full series, $\sum_{n\ge1} a_n r^n = 1$, rigorously. The tail beyond degree 90 is bounded using $|h_\alpha| \le 2$ (Carathéodory's coefficient bound on $\mathbb{D}^2$). Result:

$$0.302825279490987594821834194338 \le r_H \le 0.302825279490987594821834194339.$$

- The claimed $r$ is $1.658\times10^{-22}$ above $r_H$. This matches the PR's "$r^*\approx0.302825279490987594821834\ldots$".
- Moving $T$ by $\pm100$ or $\pm10^4$ raises $r_H$ roughly quadratically, by about $7\times10^{-23}$ and $7\times10^{-19}$. So the witness $T/L$ sits at the one-parameter optimum to within about $10^{-12}$ (see `controls.out`).

### `verify_c_gmp.c`: C99 + GMP, a different algorithm

- **Herglotz:** compute the series for $1/Q$ first, then convolve with $P$.
- **Schur:** use $f_S = 1 - 2P/(SQ+P)$, computing the series for $1/(SQ+P)$ first.
- **Result:** all 8 bound integers (`SUM_LB` and `SUM_UB` for each of the 4 cases) are **identical, digit for digit**, to `verify_stdlib.py`. This is the `diff` step in `replay.sh`.

### `controls.py`: 22 of 22 must-fail controls rejected, and the 4 baselines accepted

| ID | Control | Result |
|---|---|---|
| C01 / C02 | main $r = 302825279490987594821/10^{21}$ (Herglotz / Schur $S=10^{25}$) | sum < 1 proven: −4.40e-21 / −8.79e-46 |
| C03 / C04 | compact $r = 3028252794909875/10^{16}$ | sum < 1: −5.00e-16 / −1.00e-35 |
| C05 / C06 / C07 | truncated at $N = 20$ (Herglotz / Schur) and $N = 40$ | sum < 1: −1.29e-10 / −2.58e-35 / −6.42e-21 |
| C08–C11 | $T \pm 10^9$, $T + 10^6$ (Herglotz and Schur) | sum < 1 in every case |
| C12 / C13 | $L$ and $T$ swapped; $T = 0$ | sum < 1 |
| C14–C17 | sign flipped in $P$ or in $Q$ | $h_{00} \neq 1$. $f_S$ is not Schur: exact point with $\lvert f\rvert > 1$. Exact identity: $4\mathrm{Re}(\bar QP') = 2(L^2-T^2)\cdot\text{form} < 0$ (X01) |
| C18 / C19 | $S = -10^{25}$; $S = 0$ | not Schur: exact point with $\lvert f\rvert \ge 1$ |
| C20 / C21 | $S = 10^3$; $S = 10^{20}$ at the main $r$ | sum < 1, because the $O(1/S^2)$ term outweighs the margin |
| C22 | $r = 3/10$ | sum < 1 |

---

## Layer 2: Lean 4 kernel audit of `cc352bb`

**Pin and hashes.**
- `HEAD = cc352bb1933f15db0ffee7ba0632c93d5b154bb2`, and the working tree stayed clean before and after the replay.
- The SHA-256 hashes match PR #413 exactly:
  - `C59a.lean`: `1eec9f2a…d08a`
  - `c59a_world_record_cert.json`: `e47a1534…92b5`
  - `certify_c59a_world_record.py`: `b778a321…2420`
  - `ProofAudit.lean`: `7e216276…138e`
- The repo's own `SHA256SUMS` file also checks out (all OK).

**Build.**
- `lean-toolchain` is v4.33.1, and `lake-manifest.json` pins Mathlib `0df444a3`. Every dependency revision is identical to the local `lean_fc` cache, which I cloned in with `cp -Rc`.
- `lake build` succeeds: 2035 jobs, about 11 s for `C59a`.

**Line-by-line read of `C59a.lean` (1886 lines).**

- **Definitions (lines 25–56).** `unitBidisc`, `IsSchur`, `HasBidiscCoefficients`, `finiteMajorant`, `IsBohrAdmissible` and `bohrRadius` are **byte-identical** to Patel's `[P2026]` `certificate/EndToEnd.lean:26-57`. I compared against the pinned commit `27464dce`, fetched read-only into `p2026_ref/`. Mathematically they are the standard bidisc Bohr radius:
  - Schur means analytic on the open bidisc with $\|f\| \le 1$ (non-strict, which is the usual convention).
  - The coefficients are the actual Taylor germ at 0 (`HasSum` on a small polydisc).
  - The majorant is a square box $j, k \le N$. These partial sums increase to the full Bohr sum, so this matches the usual formulation.
  - The radius is `sSup` of the admissible radii, with 0 inserted.
- **Upper-bound reduction.** `bohrRadius_lt_of_finiteMajorant_gt_one` is sound. It uses `csSup_le`, which shows every admissible radius is ≤ some $r' < R$. So it does not exploit any junk value.
- **Herglotz reduction (`bohrRadius_lt_of_uC_diag_sum_gt_one`).**
  - With $S = 1/t$, it writes $f = \frac{1-t}{1+t} + \frac{2t}{1+t}\,g_t$, where $g_t = (Q-P)/(Q+tP)$. I checked this algebra by hand.
  - At $t = 0$, $|g_{jk}| = |h_{jk}|$ for $(j, k) \neq (0, 0)$.
  - Continuity of the finitely many coefficients in $t$ at 0 then gives some small $t > 0$, that is some large $S$, where the finite majorant exceeds 1.
  - This is an **existential** $S$, not the explicit $S = 10^{25}$. That is still valid; Layer 1(c) separately confirms that $S = 10^{25}$ works explicitly.
- **Kernel checker (`checkCert`).**
  - It runs integer recurrences `uInt` and `nextDiag`, using $|h_{jk}| = |u_{jk}| / |L+iT|^{j+k-1}$.
  - Its per-term test is $b^2 \cdot M^{d-1} \cdot r_d^{2d} \le s^2 |u|^2 r_n^{2d}$.
  - It uses $|u_{kj}| = |u_{jk}|$ (proved as `uC_swap`), so it can check only $j \le d/2$ and count each off-centre term twice.
  - Soundness proofs: `checkRow_sound`, `checkLoop_sound`, `isDiag_nextDiag`.
  - I checked the power indexing for $d = 1$, $d = 2$ and the $d \ge 3$ loop by hand.
- **Certificates.** `checkCert_44` and `checkCert_56` are proved by plain `decide` (the kernel reduces it), with `set_option maxRecDepth 100000 in` only.
- **Forbidden constructs, scanned with comments stripped.** In `C59a.lean`: zero `sorry`/`admit`, zero `axiom`, zero `native_decide`/`ofReduceBool`, zero `unsafe`/`implemented_by`/`extern`/`partial`/`opaque`/`csimp`, and no macro, elab or `#eval`. The only `set_option` key is `maxRecDepth`. A raw grep that includes comments finds only docstrings: "partial sums" at line 42, and the "ZERO native_decide/sorry" note at lines 1736–1737.

**Upstream tables against mine.** The `rows56` table (scale $10^{26}$) and `rows44` table (scale $10^{21}$) in `C59a.lean` are **identical, entry for entry,** to $\lfloor \text{scale}\cdot|h_{j,d-j}|\, r^d\rfloor$ computed by my clean-room recurrence. The kernel-certified surpluses are 86755/10²⁶ and 26867/10²¹, consistent with the exact margins above.

**Upstream `ProofAudit.lean`.** Prints `C59A_PROOF_AUDIT_PASS`. Both headline theorems use `[propext, Classical.choice, Quot.sound]`, have `hasSorry = false`, and all 6 definitions are `DefinitionSafety.safe`.

**My own `AuditCheck.lean`** (run with `lake env lean ../AuditCheck.lean`; no errors or warnings):

- **A.** Re-states both headline theorem types in my own wording via `example`; it type-checks. Their `#check` and `#print` output is in `AuditCheck.out`.
- **B.** Proves `IsSchur` equivalent to my textbook wording ("analytic on the open bidisc, and $|f(z,w)| \le 1$ whenever $|z|, |w| < 1$"). Confirms `finiteMajorant` and `bohrRadius` by `rfl`.
- **C. A form that doesn't depend on `sSup`.**
  - I proved `BddAbove` of the admissible set myself, using $f(z, w) = z$: an admissible $x$ must satisfy $x \le 1$.
  - Then `audit_strong_56`: **∀ x > 0, IsBohrAdmissible x → x < 302825279490987594822/10²¹**, and the same for 44 (`audit_strong_44`).
  - So no admissible radius reaches the bound, whatever convention `sSup` uses.
- **D. The upstream checker on my tables.**
  - `checkCert` on **my** independently generated tables (`gen_rows.py`, at different scales: 10²⁸ and 10²⁴) evaluates to `true` by kernel `decide`.
  - This yields new theorem instances `audit_K2_lt_56_from_my_table` and `audit_K2_lt_44_from_my_table`.
- **E. Kernel negative controls.** Each of these is proved to evaluate to `false` by `decide`:
  - my exact-floor table at $r = \ldots821/10^{21}$, which is below $r^*;
  - the …822 table used at the radius …821;
  - the table truncated to its first 20 antidiagonals;
  - $T$ perturbed by $+10^9$.
- **F. Axioms.** Everything uses a subset of `{propext, Classical.choice, Quot.sound}`; all 14 `#print axioms` reports were parsed.

**`leanchecker C59a`.** Replaying the module's declarations through `leanchecker` from the v4.33.1 toolchain gives exit 0. Mathlib was not re-checked with `--fresh`.

**Upstream `certify_c59a_world_record.py`.** I read it first: imports are only `json`, `math`, `os`, `sys` and `fractions`, and without `--write` it only compares against the existing JSON. Run with `python3 -I`, it passes. Its margins agree with mine, for example a Herglotz margin of $8.7386452832838050670\ldots\text{e-}22$.

**PR text.** I checked each claim against the computations above:
- "Improves T2026 by 4.05178e-16" ✓
- "Improves P2026 by 1.012405178e-12" ✓
- "$r^*\approx0.302825279490987594821834\ldots$" ✓
- "$T/L\approx1.2269592700391990$" ✓: consistent with my scan, which puts the optimum at $T \approx T_0 + 0.2$
- "Definitions verbatim from P2026" ✓: byte-identical
- "Zero `native_decide`" ✓
- The asterisk is kept ✓

---

## Caveats (none of them block the result)

1. **The Lean route differs from the explicit witness.** Lean proves the bound through the $t = 1/S \to 0$ continuity reduction, so the Schur function is existential. The explicit $S = 10^{25}$ and $S = 10^{20}$ witnesses are certified only outside Lean: by the upstream Python checker, by my Python checker, and by my C checker. Both routes are mathematically valid, and the PR describes the Lean route accurately.
2. **What "$K_2 < r$" relies on.** Reading `bohrRadius < r` as "$K_2 < r$" needs the Lean definitions to model $K_2$. They are the standard ones and identical to `[P2026]`. My `audit_strong_*` theorems remove any `sSup` ambiguity. Positivity of the true $K_2$ (Boas–Khavinson) is not formalized, but an upper bound does not need it.
3. **Toolchain version.** The toolchain is v4.33.1, below the `≥ v4.35.0` that the PR body attributes to Palomar. The kernel checked everything and `leanchecker` passed, but I did not run an export-based external checker such as `lean4export` with `nanoda`, and I did not re-check Mathlib with `--fresh`. Keeping the `*` is appropriate until maintainers decide.
4. **The bound is essentially sharp for this family.** The claimed $r$ sits only $1.66\times10^{-22}$ above the family's limit $r_H$, and the next 21-digit value down (…821) provably fails (C01, and E in Lean). Further gains need a different family, not more digits.

## Files

| File | Role |
|---|---|
| `verify_stdlib.py`, `verify_stdlib.out` | Layer 1 stdlib verifier and its output |
| `verify_c_gmp.c`, `verify_c_gmp.out` | Layer 1 C99/GMP verifier and its output (binary rebuilt by `replay.sh`) |
| `controls.py`, `controls.out` | 22 must-fail controls, 4 baselines, X01, and the $T$ scan |
| `gen_rows.py`, `my_rows56.txt`, `my_rows56_below.txt`, `my_rows44.txt` | My independent certificate tables |
| `AuditCheck.lean`, `AuditCheck.out` | My Lean audit file and its output |
| `ProofAudit.out`, `lake_build.log`, `leanchecker.out`, `upstream_certifier.out` | Upstream checks |
| `p2026_ref/`, `p2026_defs.txt`, `jac_defs.txt` | Patel's pinned Lean files and the definition comparison |
| `pr413.diff`, `main_59a.md` | PR diff and the current upstream page, fetched read-only |
| `replay.sh`, `replay.log`, `SHA256SUMS` | One-command replay, its log, and checksums of my artifacts |
| `upstream_lean/` | Pinned upstream clone (tree unmodified; `.lake/` is gitignored) |

Nothing was pushed, posted or commented on GitHub. `opt_pr_repo` and `publish_certs` were not touched.
