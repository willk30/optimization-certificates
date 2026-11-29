# C94 in Lean 4: formalization report

**Location:** `online-bin-packing-v4/lean/` (Lean `v4.33.1`, Mathlib `v4.33.1`).
**Source:** `../PROOF.md` and `../certificate/`.

## Verdict

The trace-level accounting gap **G1 is now closed in Lean**.

- **General table.** For every well-formed table `τ` with `B ≥ 1/2`, Lean proves `v4_accounting`. Take any finite input `I`, any threshold `t ∈ (0, 1/2)` that separates the final lone bins, and any valid row `rp` at `t` (`RowValid τ t rp`). Then

  ```
  (v4 τ hτ).cost I ≤ Σ_{x∈I} wt τ t rp x + C(τ),
  C(τ) = 14 + 6·#large + Σ_small L_j + 3·|tiny types|·#bands.
  ```

- **Published table.** The kernel checks `Cert.c94_constant_le_7015 : C(tbl) ≤ 7015` and `Cert.tinyB_ge : 1/2 ≤ B`. With these, `Cert.c94_accounting` gives `A(I) ≤ W(I) + 7015` with no hypotheses beyond the row's validity.

- **Master theorems.** `v4_master` and `Cert.c94_master` no longer take `hacc`. Their **only** hypothesis is the finite pricing certificate (G2), stated as:

  ```lean
  hG2 : ∀ t, t ∉ E → 0 < t → t < 1/2 → ∃ rp : RowParams, RowValid τ t rp ∧
          ∀ B : List Item, load B ≤ 1 → weightOf (wt τ t rp) B ≤ R
  ```

  From G2 they conclude: a valid packing of every input, `A(I) ≤ R·OPT(I) + 7015` (published table), and `asymptoticRatio ≤ R`.

- **G2 itself** (2,322 rows × proxy knapsacks) is still checked externally by `verify/exact.py` and `verify/v4.c`, as the brief specifies.

**Proof hygiene.**

- 0 `sorry`, 0 `admit`, 0 `axiom` declarations, 0 `native_decide`.
- 0 `unsafe`, `implemented_by`, `partial`, `extern` or `ofReduceBool` (comment-stripped scan).
- Clean build: 0 errors, 0 warnings.
- Every audited theorem uses a subset of `[propext, Classical.choice, Quot.sound]`.
- `leanchecker` exits 0.

## 1. Build and audit (all run in this session)

| Check | Command | Result |
|---|---|---|
| Forbidden tokens | `python3 scan_forbidden.py` (strips `--` and nested `/- -/` comments and strings, then word-matches `sorry admit axiom native_decide unsafe implemented_by partial extern ofReduceBool`) | `scanned 23 files, 0 forbidden-token hits`, exit 0 (`SCAN_OUTPUT.txt`) |
| Clean build | `rm -rf .lake/build && lake build` | `Build completed successfully (8730 jobs)`, **0 errors, 0 warnings**, exit 0, 1:47 wall. Covers 21 `C94/*.lean` modules + `ProofAudit` |
| Axioms | `lake env lean ProofAudit.lean > AUDIT_OUTPUT.txt` | 134 `#print axioms` lines, exit 0. 123 use `[propext, Classical.choice, Quot.sound]`. 9 use `[propext]` (the `decide +kernel` table checks, including the new `checkL_ok` and `checkTA_ok`). 2 use none. **0 `sorryAx`, 0 `Lean.ofReduceBool`** |
| Kernel replay | `lake env leanchecker C94` | exit 0, no output, 3:03 wall |
| External replay (G2) | `(cd .. && ./replay.sh)` | exit 0, 88/88 SHA256 OK, both checkers 2,322 rows, additive 7015 |

Table facts use small Boolean checkers. The kernel evaluates them with `decide +kernel`, and Lean proves each checker sound. The kernel is the only trusted component.

## 2. Files

### Earlier files (unchanged except where noted)

| File | Content |
|---|---|
| `C94/Defs.lean` | Items, packings, `OPT`, `OnlineAlg`, `cost`, asymptotic ratio |
| `C94/Algorithm.lean` | `Table`, `Table.WF`, the v4 state machine (`step`) |
| `C94/Feasibility.lean` | `ContOK`, `BinOK`, `Inv`, `step_good`, `v4`, `v4_feasible` |
| `C94/Separation.lean` | `sep_step`, `v4_sep`, `v4_threshold` (avoids any finite `E`), `binCharge`, `v4_cost_le_charge` |
| `C94/QuotaMachine.lean` | `QInv`, `v4_quota`, `v4_large_quota` |
| `C94/Charging.lean`, `C94/ThresholdClass.lean`, `C94/AnchorDiscount.lean` | Exact arithmetic lemmas: `small_class_deficit`, `tiny_band_deficit`, `LCInv`, `basic_large_deficit`, `suffix_counts`, `threshold_potential`, `anchor_small_charge`, `anchor_cover`, … |
| `C94/MainTheorem.lean` | Pricing reduction, `weighting_master`, `v4_certified_components`. **The old conditional `v4_master` (with `hacc`) was removed.** |
| `C94/FixedTableWitness.lean` | Harmonic-3 end-to-end, binding witness |
| `C94/CertData.lean`, `C94/CertTable.lean` | Published table `Cert.tbl`, `tbl_WF`, `c94`. **The old conditional `c94_master` was removed.** |

### New files (3,579 lines)

| File | Content |
|---|---|
| `C94/Census.lean` | Container *views* `(container, lone?)`, `cenN`/`cen` census sums. `Repl` bookkeeping: `openBin` appends a view, `modBin` replaces a bin's segment (`repl_join`, `repl_promoteJoin`, `repl_inplace`, `repl_addAt`). Facts from `Inv`: `views_contOK`; `views_temp` (a temporary singleton is the main container of a lone bin) |
| `C94/Trace.lean` | `StepD`/`PlaceD`: a branch-by-branch description of each transition, recording the facts the rule checked (no declared pair, quota equality or shortfall, maximality of the promoted singleton, no open container, …). `stepD_dispatch`: every transition is described |
| `C94/Invariants.lean` | Local and global invariants: `VOK`/`vok_step`, `Ctr`/`ctr_step`, `Opn`/`opn_step`, `lcOf`/`lc_step`, `AInv`/`v4_ainv` (see §3, part 1) |
| `C94/Suffix.lean` | The threshold-class suffix argument on the concrete trace: `xz_step`, `suffix_xz` |
| `C94/Weights.lean` | `RowParams`, `RowValid`, `wt`, the pool constants (`zS`, `zL`, `zA`, `ancG`, `ancB`, `rS`, `rT`, `Fband`, `tinyB`, `tinyD`), `Lsmall`, `Cconst`, item classification (`wt_large`, `wt_small`, `wt_tiny`, `wt_huge`) |
| `C94/Pools.lean` | `weight_views` (input weight = sum of container weights), `pool_decomp`, `huge_pool`, `small_pool`, `tiny_pool`, `basic_pool`, `anchor_pool` |
| `C94/Accounting.lean` | `no_two_large`, `earn_le`, `bin_ineq`, `thr_bound`, `v4_accounting`, `v4_accounting_exists` |
| `C94/Master.lean` | New `v4_master` (G2 is the only hypothesis) |
| `C94/CertMaster.lean` | Kernel checks `checkL_ok` and `checkTA_ok`, with soundness `Lsmall_eq`, `Lsmall_sum_le`, `talphaT_ge`, `tinyB_ge`, `ttypes_card`. Then `c94_constant_le_7015`, `c94_accounting`, `c94_accounting_exists`, new `c94_master` |
| `scan_forbidden.py` | The comment-stripped token scan |

## 3. G1: how each of the five missing links is now proved

### Part 1. Counting and structural invariants on the concrete `State`

All are proved by induction over `step τ`, as `v4_ainv : AInv τ ((v4 τ hτ).run I)` for every well-formed `τ` and every input.

**`VOK` (per container view).**
- A pair of class `j`:
  - has all items in `(b_j, b_{j-1}]`;
  - has an **anchor item** `a ∈ items` with `res = a.size + b_{j-1}`;
  - holds 1 item if declared and 2 if regular.
- A small container of class `j` has `j ≥ 2`, items in `(b_j, b_{j-1}]`, and is nonempty.
- A lone container is never a regular singleton.

**`Ctr` (counters equal actual counts).**
- `nS j i = #small(j,i)` and `nT k i = #tiny(k,i)`.
- `nL j = #(singletons + pairs of class j)` and `pL j = #pairs(j)`.
- All of these count both main and partner slots.

**`Opn` (open containers).** Each small class has at most one container with `items.length < i`. Each tiny band has at most one container with `tinyOpen τ k i c`.

**`lc_step` (large-class bookkeeping).** For every class `j`, `(n, P, q, N) = (nL j, pL j, #declared pairs, #items of class j)` takes an `LCStep (d j)` on every transition. The step types are: `complete` / `single` / `newPair` / `inplace` / `promote` / `idle`. Hence `LCInv (d j)` holds on the real trace:
- `N + q = n + P`;
- `P ≤ ⌊dn⌋`;
- `dn − P ≤ 2`;
- `(1+d)n ≤ N + 2(1+d)`.

`LCInv.consequences` then gives `q ≤ 4` and `n ≤ N/(1+d) + 2`.

**One large container per bin.** `no_two_large` shows no bin ever holds two large-class containers, of the same class or not:
- a singleton reserves its size in `(1/3, 1/2]`, so it is negative;
- a pair reserves `> 2/3`, so it is positive;
- `BinOK` requires opposite signs and total reservation `≤ 1`.

This is derived directly from `BinOK`, so no new inductive invariant is needed.

### Part 2. Row weights and pool regrouping

**`wt τ t rp`** is exactly the PROOF.md weight, written with the threshold `t`:

| Item | Weight |
|---|---|
| Huge | `chargeOf t w s` (1 if `s ≥ 1−t`, else `w`) |
| Threshold large class (`b_k < t ≤ b_{k−1}`) | `u` if `s ≤ t`, else `v` |
| Eligible anchor class | `zA = (1−dβ)/(1+d)`, plus `β` above `g = 1−y−b_{j−1}`, with `β = (1−w)(g−b_j)` |
| Other large class | `((1−d)·charge(b_{j−1}) + d·charge(2b_{j−1}))/(1+d)` |
| Small class | `z_j = Σα_i charge(i b_{j−1}) / Σ iα_i` |
| Tiny | `f·D·s`, with `D = Σα_i charge(T_i)/B` and `B = min_bands Σ α_i max(T_i−h, l⌊T_i/h⌋)` |

**`RowValid τ t rp`** requires:
- `x < t < y`;
- `0 ≤ u ≤ v ≤ 1`, `0 ≤ w ≤ 1`, `f ≥ 1`;
- the three dual inequalities when `t` lies in a large class;
- for the anchor class: `y ≤ 1/3`, `1 − 2b_{j−1} ≤ x`, `b_j < g < b_{j−1}`.

**`pool_decomp`** splits any census into huge + large `j ∈ [2,L]` + small `j ∈ (L,M]` + tiny `k ∈ [1,nb]`. **`weight_views`** shows `Σ_{x∈I} wt x = Σ_views contW`.

**Huge pool.** `huge_pool`: charge equals weight.

**Small classes.** `small_pool` gives deficit `≤ L_j` via `small_class_deficit`. Its inputs are the machine facts:
- `n_i = nS j i` and `e_i ≤ 1`;
- `N ≥ Σ i n_i − (J−1)`, from `Opn` plus nonemptiness.

**Tiny bands.** `tiny_pool` gives deficit `≤ 3|types|` via `tiny_band_deficit` and `pool_charge_bound`.
- `Table.WF.tiny_closed`: every closed container holds `> F_i`. This uses `tiny_count_closed` / `tiny_vol_closed` on the machine invariant.
- Hence `Ld ≥ Σ n_i F_i − 1`.
- `D ≤ 2` follows from `B ≥ 1/2` and `Σα_i r_i ≤ 1` (`Table.tinyD_le_two`).
- `f ≥ 1` comes from `RowValid`; the row's tiny factor is G2 data.

**Basic large classes.** `basic_pool` gives deficit `≤ 6` via `basic_large_deficit` on the machine `LCInv`.
- Singleton charge equals the endpoint charge `charge(b_{j−1})`, because `t ∉ (b_j, b_{j−1}]`.
- Pair charge is `≤ charge(2b_{j−1})` by `chargeOf_mono_pos`, since the anchor gives `res ≤ 2b_{j−1}`.

**Endpoint avoidance is not needed for G1.** Every charge test in `wt` is written with `t` itself. The cut property ("no class boundary or fixed reservation or complement falls strictly inside `(x,y)`") is only needed to identify these `t`-based weights with the row-based numbers that `exact.py` and `v4.c` compute. That identification is part of G2. `v4_threshold` still lets the master theorem avoid any finite endpoint set `E`.

### Part 3. Threshold-class suffix argument (`Suffix.lean`, `Accounting.thr_bound`)

**Monotonicity per step.** Define:
- `X = #singletons(k) − #big temporary singletons(k)`;
- `Z = #pairs(k) − #good pairs(k)`, where a pair is good if it is matched or holds an item `> t`.

`xz_step` proves `X' ≥ X` and `Z' ≤ Z` on every transition that has a big temporary singleton of class `k` before or after it. The proof works case by case on `StepD`:
- Promotions use `List.argmax` maximality (`hmax`) and the fact that eligibility depends only on the class (`big_of_max`).
- `pairOpen` happens only when the class has no temporary singleton.
- An in-place pair keeps the promoted big item.
- Joined pairs are matched.
- `hasBT_back` transfers "big temporary present after" to "present before" for steps that create none.

**The suffix.** `suffix_xz` takes `i₀ = Nat.findGreatest (no big temporary singleton after I.take i₀)` and inducts along the suffix. The result is `X(end) ≥ X(τ₀) = S₀` and `Z(end) ≤ Z(τ₀) ≤ P₀`.

**Assembling `thr_bound`.**
- At termination every temporary singleton is big, by separation (lone negative ⇒ `t < res`). Hence `m ≤ S − S₀` and `K ≥ P − P₀`.
- The quota invariants at both instants (`v4_large_quota` on `I.take i₀` and on `I`) and `suffix_counts` give `m ≤ (1−d)z + 2` and `K ≥ dz − 2`.
- `z = n − n₀ ≥ 0` comes from `nL_le_run`.
- `q ≤ 4` comes from the machine `LCInv`.
- `earn_le` / `bin_ineq` give the per-bin earnings:
  - temporary singleton: `v`;
  - regular singleton: `u + w`, from a positive partner;
  - pair: `2u − u[declared] + p[good]`, from a negative partner (charge `≥ 1−w`) or a big item (`thr_weight`).
- These give `Φ ≥ 2uP + (u+w)S + (v−u−w)m + pK − 4u`.
- `threshold_potential` then gives `Φ ≥ n − 14`.

### Part 4. Actual-size anchor on the concrete trace

`VOK` carries the anchor invariant `∃ a ∈ c.items, c.res = a.size + b_{j−1}` for every pair. It is preserved by all three pair-forming branches:
- `newPair` (join or open): anchor = the arriving item;
- `inplace`: `V = x + b_{j−1}`, anchor = the arriving `x`;
- `promoteJoin`: the singleton `[y]` with `res = y` becomes `res = y + b_{j−1}`, anchor = `y`.

`complete` keeps the reservation and the anchor.

`anchor_pool` then works as follows:
- A pair whose anchor is `≤ g` has charge `w` (`anchor_small_charge`, using `t < y`).
- A costly pair contains an item `> g`, so `#costly ≤ min(P, N_H)`. PROOF.md argues "distinct anchors" via an injection. Here the bound is obtained more directly: containers have disjoint item lists, so `Σ_pairs [costly] ≤ Σ_containers #{items > g} = N_H`. No injection lemma is needed (`costly_pairs_le` is unused).
- `anchor_cover`, with the machine `LCInv`, gives class deficit `≤ 4 ≤ 6`.

### Part 5. Constant, assembly and kernel checks

**`bin_ineq`.** For every final bin:

```
1 + earn ≤ Σ(other charges + threshold-container weight) + [has threshold container]
```

**`v4_accounting`.**
1. Sum `bin_ineq` over all bins.
2. Use `thr_bound`. If no large class contains `t`, the class index is 0, which has no containers.
3. Regroup the rest with `pool_decomp`.
4. Bound each pool: huge `0`, large `6`, small `L_j`, tiny `3m`.

**`C(τ)`** sums `Σ_small L_j` exactly; PROOF.md's ceiling is not taken. For the published table:

- **`checkL_ok` + `Lsmall_eq` + `Lsmall_sum_le`: `Σ_{j=343}^{903} L_j ≤ 4253`.**
  - Each `L_j` is the exact fraction `((m−1)M + (J−1+mJ−Σi)D)/M` from the share row (`D` = row denominator, `M = Σ i·s_i`).
  - It is rounded up to a multiple of `10⁻⁶` and the rounded values are summed.
  - Soundness relates the fraction to the real `Lsmall`, which is defined via `Finset.card`, `max'` and the `lookup` shares.
  - Python value: `Σ L_j = 4252.2630…`.
- **`checkTA_ok` + `talphaT_ge` + `tinyB_ge`: `B ≥ 1/2`.**
  - `Σ_i α_i T_i ≥ 81/160` is checked as an exact fraction sum (`fsum`).
  - Every band therefore has `Σ α_i F_i ≥ Σ α_i(T_i − h) ≥ 81/160 − 1/160 = 1/2`.
  - Python value: actual `B = 0.63675…`.
  - So `D ≤ 2` holds on every row unconditionally, as PROOF.md claims.
- **`ttypes_card`:** 9 tiny types.
- **`c94_constant_le_7015`:** `14 + 6·341 + Σ L_j + 3·9·26 ≤ 14 + 2046 + 4253 + 702 = 7015`.

## 4. What remains: G2 only

G2 is the hypothesis `hG2` of `v4_master` / `Cert.c94_master`: for every threshold outside the finite scenario endpoint set, the certificate supplies valid row parameters under which every bin of load `≤ 1` has `wt`-weight `≤ R`.

Concretely, G2 bundles three things:

1. **Coverage and lookup.** The 2,322 rows cover `[0, 1/2]`, so the row `(x,y) ∋ t` and its duals `(u,v,w)`, tiny factor and anchor class can be read off.
2. **Cut property.** Within a row, the row-based weights computed by the checkers equal the `t`-based `wt` above.
3. **Proxy knapsacks.** The two proxy-knapsack families are bounded so that `bin_weight_le_of_pricing` applies.

All three are verified by `exact.py` (Fraction) and `v4.c` (GMP) through `replay.sh`, and are not verified in the Lean kernel.

Everything else is kernel-verified:
- the algorithm;
- feasibility;
- separation and the threshold;
- every counting, quota, suffix and anchor invariant on the real trace;
- the pool regrouping;
- the constant 7015;
- the deduction from G2 to `A ≤ R·OPT + 7015` and `ratio ≤ R`.

## 5. PROOF.md claim → Lean theorem

Status key:
- **M** = proved about the concrete v4 machine for every well-formed table, hence for the published table.
- **L** = exact standalone lemma.
- **K** = kernel-evaluated check on the published data, with a soundness proof.
- **X** = verified externally (G2).

| PROOF.md claim | Lean | Status |
|---|---|---|
| Algorithm, reservations, rules 1–4, quota rule, tiny closure | `Algorithm.lean`, `stepD_dispatch` | M |
| Published table well-formed | `Cert.tbl_WF` | K |
| Physical feasibility | `v4_feasible`, `Cert.c94_feasible` | M |
| Separation; threshold avoiding endpoints | `v4_sep`, `v4_threshold` | M |
| Charges; paired bins sum ≥ 1; lone bins charge 1 | `pair_charge_ge_one`, `chargeOf_lone*`, used in `bin_ineq` | L / M |
| Quota counters = actual container counts | `Ctr`, `ctr_step`, `v4_ainv` | **M** |
| At most one open container per small class / tiny band | `Opn`, `opn_step` | **M** |
| `e_i ≤ 1`; pool charge `≤ nΣα r + m` | `v4_quota`, `pool_charge_bound` | M / L |
| Small-class deficit `≤ L_j` on the run | `small_pool` | **M** |
| Tiny band deficit `≤ 3m`; closed load `> F_i`; `D ≤ 2` | `tiny_pool`, `Table.WF.tiny_closed`, `Table.tinyD_le_two`, `Cert.tinyB_ge` | **M / K** |
| `0 ≤ dn − P ≤ 2`, `N + q = n + P`, `q ≤ 4`, `n ≤ N/(1+d) + 2` on the run | `lc_step`, `AInv.lc`, `LCInv.consequences` | **M** |
| Endpoint charge bound; basic large deficit `≤ 6` | `basic_pool` | **M** |
| A bin holds at most one large container | `no_two_large` | **M** |
| Suffix: choice of `τ`, temporary singletons end regular, new pairs matched or big | `xz_step`, `suffix_xz` | **M** |
| `Φ ≥ 2uP + (u+w)S + (v−u−w)m + pK − 4u ≥ n − 14` | `earn_le`, `bin_ineq`, `thr_bound` (with `threshold_potential`) | **M** |
| Anchor item with `res = anchor + h`; costly pairs `≤ min(P, N_H)`; deficit `≤ 4` | `VOK` (pair anchor), `anchor_pool` | **M** |
| `A ≤ W + C` | `v4_accounting`, `v4_accounting_exists` | **M** |
| `C = 14 + 6·341 + ⌈Σ L_j⌉ + 702 = 7015` | `Cert.Lsmall_sum_le`, `Cert.c94_constant_le_7015`, `Cert.c94_accounting` | **K / M** |
| Pricing reduction; two families | `pricing_bound`, `bin_weight_le_of_pricing` | L |
| Knapsack bound for all 2,322 rows; cut property | `exact.py`, `v4.c` | X (= G2) |
| `A ≤ R·OPT + 7015`, limsup `≤ R` | `v4_master`, `Cert.c94_master` (hypothesis G2 only) | M + G2 |
| Harmonic-3 end-to-end; binding witness and LP certificate | `Harmonic3.competitive`, `Binding.*`, `Cert.binding_classes` | L / K |

## 6. Faithfulness notes on the machine model

- **Bin order and ties.** Bins are kept in creation order, so "first" = list order. "Largest" = `List.argmax`, i.e. ties go to the earliest bin.
- **Signs and regularization.** Positive means reservation `> 1/2`. Joining a lone bin applies `mkRegular` to its main container; this only changes a temporary singleton.
- **Open containers.** The open container of a small class or tiny band is found with `find?`. Uniqueness is now proved (`Opn`).
- **Published-table indexing.**
  - Large classes are `2..342` (`b₃₄₂ = 1/3`) and small classes `343..903`.
  - Pool `904` holds the 9 tiny types.
  - `d_j` is the type-2 share.
  - There are 26 bands, `1/160 > … > 1/191 > 0`.
  - The closure rule matches `exact.py`'s hybrid rule `F = max(T − h, ⌊T/h⌋·l)`.
- **Item weights match `exact.py`.** `wt` agrees with `exact.py`'s `weights`/`apply_anchors` (anchor scale 1, `β = (1−w)(g−b)`, threshold class taken from the row's lower endpoint). It also matches `additive_bound` (`6·(last_large−1) + 3·|p[904]|·band_count + 14 + ⌈Σ small_allowance⌉`).
