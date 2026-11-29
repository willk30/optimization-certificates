import C94.MainTheorem
import C94.Charging

/-!
# C94 — concrete end-to-end instances

## Part 1: an unconditional end-to-end instance of the master theorem (Harmonic-3)

A complete deterministic online algorithm (huge items `> 1/2` alone; medium items `(1/3,1/2]`
two per bin; small items `≤ 1/3` by Next Fit), its feasibility, its online accounting
`A(I) ≤ W(I) + 2`, and the offline pricing of every feasible bin by the proxy reduction
`pricing_bound` (proxies `(1/2, 1)`, `(1/3, 1/2)`, fractional density `3/2`, proxy knapsack
`≤ 1/4`).  The master theorem then gives, with no remaining hypotheses,
`A(I) ≤ (7/4)·OPT(I) + 2` for every finite input, and asymptotic ratio `≤ 7/4`.
This shows the hypotheses of `weighting_master` and `pricing_bound` are satisfiable by a real
online algorithm.

## Part 2: the v4 fixed-table binding witness (`results/binding.txt`, `results/feasible-bin.txt`,
`results/fixed-table-lp`)

Exact rational checks of the whole-bin binding pattern on row `(501/2000, 251/1000)`:
its strict feasibility, the exact weight equation `= R`, the reconstruction of the two class
weights from `certificate/proportions` and the container charges, and a concrete rational
unit-load bin of actual items realizing weight within `7.3·10⁻¹⁹` of `R`.
-/

namespace C94

/-! ## Part 1: Harmonic-3 -/

namespace Harmonic3

/-- Item weights: huge `1`, medium `1/2`, small `3/2 · size`. -/
noncomputable def wt (x : Item) : ℝ :=
  if 1 / 2 < x.size then 1 else if 1 / 3 < x.size then 1 / 2 else 3 / 2 * x.size

lemma wt_nonneg (x : Item) : 0 ≤ wt x := by
  unfold wt; have := x.pos; split_ifs <;> linarith

lemma weightOf_nonneg (b : List Item) : 0 ≤ weightOf wt b := by
  unfold weightOf
  exact List.sum_nonneg (fun r hr => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr; exact wt_nonneg x)

structure St where
  curM : List Item
  curS : List Item
  rest : List (List Item)

/-- A possibly empty open bin. -/
def opt (b : List Item) : List (List Item) := if b = [] then [] else [b]

def pack (s : St) : List (List Item) := opt s.curM ++ opt s.curS ++ s.rest

noncomputable def step (s : St) (x : Item) : St :=
  if 1 / 2 < x.size then { s with rest := s.rest ++ [[x]] }
  else if 1 / 3 < x.size then
    (if s.curM = [] then { s with curM := [x] }
     else { s with curM := [], rest := s.rest ++ [s.curM ++ [x]] })
  else if s.curS ≠ [] ∧ load s.curS + x.size ≤ 1 then { s with curS := s.curS ++ [x] }
  else { s with curS := [x], rest := s.rest ++ opt s.curS }

structure Inv (s : St) : Prop where
  rest_ok : ∀ b ∈ s.rest, load b ≤ 1 ∧ 1 ≤ weightOf wt b
  curM_len : s.curM.length ≤ 1
  curM_med : ∀ y ∈ s.curM, 1 / 3 < y.size ∧ y.size ≤ 1 / 2
  curS_small : ∀ y ∈ s.curS, y.size ≤ 1 / 3
  curS_load : load s.curS ≤ 1

lemma wt_huge {y : Item} (h : 1 / 2 < y.size) : wt y = 1 := by
  unfold wt; rw [if_pos h]

lemma opt_nil : opt [] = [] := by simp [opt]
lemma opt_ne {b : List Item} (h : b ≠ []) : opt b = [b] := by simp [opt, h]

lemma inv_init : Inv ⟨[], [], []⟩ := ⟨by simp, by simp, by simp, by simp, by simp⟩

lemma wt_small {y : Item} (h : y.size ≤ 1 / 3) : wt y = 3 / 2 * y.size := by
  unfold wt; rw [if_neg (by linarith), if_neg (by linarith)]

lemma wt_med {y : Item} (h1 : 1 / 3 < y.size) (h2 : y.size ≤ 1 / 2) : wt y = 1 / 2 := by
  unfold wt; rw [if_neg (by linarith), if_pos h1]

lemma weightOf_small {b : List Item} (h : ∀ y ∈ b, y.size ≤ 1 / 3) :
    weightOf wt b = 3 / 2 * load b := by
  induction b with
  | nil => simp [weightOf]
  | cons y b ih =>
    simp only [weightOf, List.map_cons, List.sum_cons, load_cons] at ih ⊢
    rw [wt_small (h y (by simp)), ih (fun z hz => h z (by simp [hz]))]; ring

lemma inv_step (s : St) (x : Item) (h : Inv s) : Inv (step s x) := by
  have hx1 := x.le_one
  unfold step
  split_ifs with h1 h2 h3 h4
  · -- huge
    refine ⟨?_, h.curM_len, h.curM_med, h.curS_small, h.curS_load⟩
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact h.rest_ok b hb
    · simp at hb; subst hb
      refine ⟨by simpa using hx1, ?_⟩
      simp only [weightOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wt_huge h1]
      norm_num
  · -- medium, open a pair bin
    exact ⟨h.rest_ok, by simp, fun y hy => by simp at hy; subst hy; exact ⟨h2, not_lt.1 h1⟩,
      h.curS_small, h.curS_load⟩
  · -- medium, complete the pair
    have hlen := h.curM_len
    obtain ⟨y, hy⟩ : ∃ y, s.curM = [y] := by
      match hm : s.curM, hlen with
      | [], _ => exact absurd hm h3
      | [y], _ => exact ⟨y, rfl⟩
    have hymed := h.curM_med y (by simp [hy])
    refine ⟨?_, by simp, by simp, h.curS_small, h.curS_load⟩
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact h.rest_ok b hb
    · simp at hb; subst hb
      rw [hy]
      refine ⟨by simp; linarith, ?_⟩
      simp [weightOf, wt_med hymed.1 hymed.2, wt_med h2 (not_lt.1 h1)]; norm_num
  · -- small, fits in the current Next-Fit bin
    refine ⟨h.rest_ok, h.curM_len, h.curM_med, ?_, by simpa using h4.2⟩
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.curS_small y hy
    · simp at hy; subst hy; exact not_lt.1 h2
  · -- small, open a new Next-Fit bin and close the old one
    refine ⟨?_, h.curM_len, h.curM_med, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact h.rest_ok b hb
      · unfold opt at hb
        split_ifs at hb with hS
        · simp at hb
        · simp at hb; subst hb
          refine ⟨h.curS_load, ?_⟩
          rw [weightOf_small h.curS_small]
          have : 1 < load s.curS + x.size := by
            by_contra hc; exact h4 ⟨hS, not_lt.1 hc⟩
          have := not_lt.1 h2
          linarith
    · intro y hy; simp at hy; subst hy; exact not_lt.1 h2
    · simp; linarith [not_lt.1 h2]

lemma perm_cons_end (a : List Item) (L : List (List Item)) : (a :: L).Perm (L ++ [a]) :=
  (List.perm_append_singleton a L).symm

lemma noReloc (s : St) (x : Item) (_h : Inv s) : NoReloc (pack s) (pack (step s x)) x := by
  unfold step
  split_ifs with h1 h2 h3 h4
  · left; simp [pack, List.append_assoc]
  · left
    simp only [pack, h3, opt_nil, opt_ne (List.cons_ne_nil x []), List.nil_append,
      List.singleton_append]
    exact perm_cons_end [x] (opt s.curS ++ s.rest)
  · right
    refine ⟨[], s.curM, opt s.curS ++ s.rest, s.curM ++ [x], ?_, ?_, List.Perm.refl _⟩
    · simp only [pack, opt_ne h3, List.nil_append, List.cons_append]
    · simp only [pack, opt_nil, List.nil_append]
      have := (perm_cons_end (s.curM ++ [x]) (opt s.curS ++ s.rest)).symm
      simpa only [List.append_assoc] using this
  · right
    refine ⟨opt s.curM, s.curS, s.rest, s.curS ++ [x], ?_, ?_, List.Perm.refl _⟩
    · simp only [pack, opt_ne h4.1, List.append_assoc, List.singleton_append]
    · simp only [pack, opt_ne (by simp : s.curS ++ [x] ≠ []), List.append_assoc,
        List.singleton_append]
      exact List.Perm.refl _
  · left
    simp only [pack, opt_ne (List.cons_ne_nil x []), List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [List.singleton_append]
    refine (List.Perm.cons _ List.perm_append_comm).trans ?_
    simpa only [List.append_assoc] using perm_cons_end [x] (opt s.curS ++ s.rest)

/-- The Harmonic-3 online algorithm. -/
noncomputable def alg : OnlineAlg where
  σ := St
  init := ⟨[], [], []⟩
  step := step
  pack := pack
  inv := Inv
  inv_init := inv_init
  inv_step := inv_step
  pack_init := by simp [pack, opt]
  noReloc := noReloc

lemma feasible : alg.Feasible := by
  intro I b hb
  have h := alg.inv_run I
  change Inv (alg.run I) at h
  change b ∈ pack (alg.run I) at hb
  unfold pack opt at hb
  simp only [List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · split_ifs at hb
    · simp at hb
    · simp at hb; subst hb
      have := load_le_card_mul (h := 1 / 2) (fun y hy => (h.curM_med y hy).2)
      have hl : ((alg.run I).curM.length : ℝ) ≤ 1 := by exact_mod_cast h.curM_len
      nlinarith
  · split_ifs at hb
    · simp at hb
    · simp at hb; subst hb; exact h.curS_load
  · exact (h.rest_ok b hb).1

lemma opt_length (b : List Item) : (opt b).length ≤ 1 := by unfold opt; split_ifs <;> simp

/-- Online accounting: `A(I) ≤ W(I) + 2`. -/
lemma charge (I : List Item) : (alg.cost I : ℝ) ≤ weightOf wt I + 2 := by
  have h := alg.inv_run I
  change Inv (alg.run I) at h
  set s := alg.run I
  have hperm := alg.pack_perm I
  have hW : weightOf wt I = ((pack s).map (weightOf wt)).sum := by
    rw [← weightOf_perm wt hperm, weightOf_flatten]; rfl
  have hcost : (alg.cost I : ℝ) ≤ 2 + s.rest.length := by
    unfold OnlineAlg.cost OnlineAlg.packing
    change ((pack s).length : ℝ) ≤ _
    unfold pack
    simp only [List.length_append, Nat.cast_add]
    have := opt_length s.curM; have := opt_length s.curS
    have : ((opt s.curM).length : ℝ) ≤ 1 := by exact_mod_cast opt_length s.curM
    have : ((opt s.curS).length : ℝ) ≤ 1 := by exact_mod_cast opt_length s.curS
    linarith
  have hrest : (s.rest.length : ℝ) ≤ (s.rest.map (weightOf wt)).sum := by
    have := List.card_nsmul_le_sum (s.rest.map (weightOf wt)) 1 (by
      intro r hr; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr; exact (h.rest_ok b hb).2)
    simpa using this
  have hsplit : ((pack s).map (weightOf wt)).sum =
      ((opt s.curM ++ opt s.curS).map (weightOf wt)).sum + (s.rest.map (weightOf wt)).sum := by
    unfold pack; simp only [List.map_append, List.sum_append]
  have hnn : 0 ≤ ((opt s.curM ++ opt s.curS).map (weightOf wt)).sum :=
    List.sum_nonneg (fun r hr => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hr; exact weightOf_nonneg b)
  rw [hW, hsplit]; linarith

/-- Proxies: `0 ↦ (1/2, 1)` (huge), `1 ↦ (1/3, 1/2)` (medium). -/
noncomputable def prox (x : Item) : Option ℕ :=
  if 1 / 2 < x.size then some 0 else if 1 / 3 < x.size then some 1 else none
noncomputable def ps : ℕ → ℝ := fun j => if j = 0 then 1 / 2 else 1 / 3
noncomputable def ph : ℕ → ℝ := fun j => if j = 0 then 1 else 1 / 2

/-- The proxy knapsack: `Σ m_j (h_j - (3/2) s_j) = m₀/4 ≤ 1/4` whenever `m₀/2 + m₁/3 < 1`. -/
lemma knap (m : ℕ → ℕ) (hm : (∀ j ∈ ({0, 1} : Finset ℕ), m j = 0) ∨
      (∑ j ∈ ({0, 1} : Finset ℕ), (m j : ℝ) * ps j) < 1) :
    ∑ j ∈ ({0, 1} : Finset ℕ), (m j : ℝ) * (ph j - 3 / 2 * ps j) ≤ 1 / 4 := by
  rw [Finset.sum_pair (by norm_num)] at hm ⊢
  simp only [ps, ph, if_true, one_ne_zero, if_false] at hm ⊢
  rcases hm with hm | hm
  · rw [hm 0 (by simp)]; norm_num
  · have : m 0 ≤ 1 := by
      by_contra hc
      have : (2 : ℝ) ≤ m 0 := by exact_mod_cast (by omega : 2 ≤ m 0)
      have : (0 : ℝ) ≤ m 1 := Nat.cast_nonneg _
      nlinarith
    have : (m 0 : ℝ) ≤ 1 := by exact_mod_cast this
    nlinarith

/-- Every feasible bin has Harmonic-3 weight at most `7/4` (offline pricing). -/
lemma bin_bound (B : List Item) (hB : load B ≤ 1) : weightOf wt B ≤ 7 / 4 := by
  have := pricing_bound ({0, 1} : Finset ℕ) ps ph prox (3 / 2) 1 (1 / 4) wt (by norm_num)
    (fun x hx => by
      unfold prox at hx
      split_ifs at hx with h1 h2
      exact le_of_eq (wt_small (not_lt.1 h2)))
    (fun x j hx => by
      unfold prox at hx
      split_ifs at hx with h1 h2
      · simp at hx; subst hx
        refine ⟨by simp, by simp only [ps]; exact h1, ?_⟩
        rw [wt_huge h1]; simp only [ph]; exact le_rfl
      · simp at hx; subst hx
        refine ⟨by simp, by simp only [ps, if_neg one_ne_zero]; exact h2, ?_⟩
        rw [wt_med h2 (not_lt.1 h1)]; simp only [ph, if_neg one_ne_zero]; exact le_rfl)
    knap B hB
  linarith

/-- **End-to-end:** for every finite input, Harmonic-3 produces a valid packing with
`A(I) ≤ (7/4) OPT(I) + 2`, and its asymptotic competitive ratio is at most `7/4`. -/
theorem competitive :
    (∀ I, IsPacking I (alg.packing I)) ∧ alg.AdditiveBound (7 / 4) 2 ∧
      alg.asymptoticRatio ≤ ((7 / 4 : ℝ) : EReal) :=
  weighting_master alg feasible (7 / 4) 2 (fun _ => wt) charge (fun _ B hB => bin_bound B hB)

end Harmonic3

/-! ## Part 2: the v4 binding witness -/

namespace Binding

/-- The certified ratio `R` of `constants/94a.md`. -/
noncomputable def R : ℝ :=
  201431855117992903200674131547545287965417 / 128261399737095411415305145034022600000000

theorem R_lt : R < 1.570479158429 := by unfold R; norm_num
theorem R_gt : 1.5704791584286 < R := by unfold R; norm_num
/-- `R` clears `1.5705` by more than `0.0000208415`. -/
theorem R_clears : R + 0.0000208415 < 1.5705 := by unfold R; norm_num

/-- Binding row `(x, y) = (501/2000, 251/1000)`, dual price `w`. -/
noncomputable def rx : ℝ := 501 / 2000
noncomputable def ry : ℝ := 251 / 1000
noncomputable def w : ℝ := 58893049 / 75000000

/-- Charged tiny density on the binding row (tiny factor `f = 1`). -/
noncomputable def D : ℝ := 2318291742624454596892229 / 1476182660244665564303158
/-- Class 612 = `(1/8, 251/2000]`, class 869 = `(1/134, 1/133]`. -/
noncomputable def h612 : ℝ := 58893049 / 300000000
noncomputable def h869 : ℝ := 162118664805509 / 13832790400000000

/-- Class 612 has types `{2,3,7}`; every type reservation `i·251/2000` has charge one at
every threshold `t` of the binding row. -/
theorem class612_charges (t : ℝ) (ht1 : rx < t) (ht2 : t < ry) :
    chargeOf t w (2 * (251 / 2000)) = 1 ∧ chargeOf t w (3 * (251 / 2000)) = 1 ∧
      chargeOf t w (7 * (251 / 2000)) = 1 := by
  unfold rx ry at *
  refine ⟨chargeOf_loneNeg (by norm_num) (by linarith), chargeOf_loneNeg (by norm_num) (by linarith),
    chargeOf_lonePos (by norm_num) (by linarith)⟩

/-- The class-612 cardinality weight `z = (Σ α_i r_i)/(Σ i α_i)` from
`certificate/proportions` with all `r_i = 1` equals the item weight in `binding.txt`. -/
theorem class612_weight :
    (13338039 / 58893049 + 11390287 / 58893049 + 34164723 / 58893049 : ℝ) /
      (2 * (13338039 / 58893049) + 3 * (11390287 / 58893049) + 7 * (34164723 / 58893049)) =
      h612 := by
  unfold h612; norm_num

/-- Class 869 has types `{37,38,39,43,44,57,64,66,133}` with upper endpoint `1/133`.  The
first eight type reservations `i/133` are negative and above every threshold of the row; the
last (`133/133 = 1`) is positive with gap `0 < t`.  Hence every type has charge one. -/
theorem class869_charges (t : ℝ) (ht1 : rx < t) (ht2 : t < ry) :
    (∀ i ∈ ({37, 38, 39, 43, 44, 57, 64, 66} : Finset ℕ), chargeOf t w ((i : ℝ) * (1 / 133)) = 1)
      ∧ chargeOf t w ((133 : ℕ) * (1 / 133 : ℝ)) = 1 := by
  unfold rx ry at *
  refine ⟨fun i hi => ?_, chargeOf_lonePos (by norm_num) (by norm_num; linarith)⟩
  have hlo : (37 : ℝ) ≤ i := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hhi : (i : ℝ) ≤ 66 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  apply chargeOf_loneNeg
  · push Not; nlinarith
  · nlinarith

/-- The class-869 cardinality weight from `certificate/proportions` (all charges one). -/
theorem class869_weight :
    (36959144768832 / 162118664805509 + 3170897823808 / 162118664805509 +
        161971334976 / 162118664805509 + 1961557234208 / 162118664805509 +
        29234046321480 / 162118664805509 + 3632177701152 / 162118664805509 +
        5525400056605 / 162118664805509 + 6399778204352 / 162118664805509 +
        75073691360096 / 162118664805509 : ℝ) /
      (37 * (36959144768832 / 162118664805509) + 38 * (3170897823808 / 162118664805509) +
        39 * (161971334976 / 162118664805509) + 43 * (1961557234208 / 162118664805509) +
        44 * (29234046321480 / 162118664805509) + 57 * (3632177701152 / 162118664805509) +
        64 * (5525400056605 / 162118664805509) + 66 * (6399778204352 / 162118664805509) +
        133 * (75073691360096 / 162118664805509)) = h869 := by
  unfold h869; norm_num

/-- The class-612 and class-869 shares sum to one (`certificate/proportions`). -/
theorem shares_sum_one :
    (13338039 / 58893049 + 11390287 / 58893049 + 34164723 / 58893049 : ℝ) = 1 ∧
    (36959144768832 / 162118664805509 + 3170897823808 / 162118664805509 +
        161971334976 / 162118664805509 + 1961557234208 / 162118664805509 +
        29234046321480 / 162118664805509 + 3632177701152 / 162118664805509 +
        5525400056605 / 162118664805509 + 6399778204352 / 162118664805509 +
        75073691360096 / 162118664805509 : ℝ) = 1 := by
  constructor <;> norm_num

/-- The binding whole-bin pattern: 7 items of infimum `1/8`, 16 of infimum `1/134`,
remaining tiny volume `3/536`. -/
theorem pattern_volume : 7 * (1 / 8 : ℝ) + 16 * (1 / 134) + 3 / 536 = 1 := by norm_num
theorem pattern_strict : 7 * (1 / 8 : ℝ) + 16 * (1 / 134) < 1 := by norm_num

/-- **Fixed-table LP binding equation** (`results/fixed-table-lp`: one pattern, multiplier 1):
`offset + c·D + Σ m_j (h_j - D s_j) = R` with offset `0`, capacity `1`, and the coefficients
on `u, v, w` all zero (both classes are small, their weights do not involve `u, v, w`). -/
theorem pattern_weight :
    0 + 1 * D + 7 * (h612 - D * (1 / 8)) + 16 * (h869 - D * (1 / 134)) = R := by
  unfold D h612 h869 R; norm_num

/-- Equivalent form: discrete weights plus fractional tiny fill of the remaining volume. -/
theorem pattern_weight' : 7 * h612 + 16 * h869 + D * (3 / 536) = R := by
  unfold D h612 h869 R; norm_num

/-! ### Rational unit-load realization (`results/feasible-bin.txt`) -/

noncomputable def a1 : ℝ := 6250000000000000001 / 50000000000000000000
noncomputable def a2 : ℝ := 25000000000000000067 / 3350000000000000000000
noncomputable def a3 : ℝ := 18749999999999998459 / 3350000000000000000000

noncomputable def x1 : Item := ⟨a1, by unfold a1; norm_num, by unfold a1; norm_num⟩
noncomputable def x2 : Item := ⟨a2, by unfold a2; norm_num, by unfold a2; norm_num⟩
noncomputable def x3 : Item := ⟨a3, by unfold a3; norm_num, by unfold a3; norm_num⟩

/-- The realized bin: 7 copies of `x1`, 16 of `x2`, one tiny item `x3`. -/
noncomputable def bin : List Item := List.replicate 7 x1 ++ List.replicate 16 x2 ++ [x3]

/-- The threshold used by `feasible_bin.py` lies strictly inside the binding row. -/
theorem threshold_in_row : rx < 25050000000000000001 / 100000000000000000000 ∧
    (25050000000000000001 / 100000000000000000000 : ℝ) < ry := by
  unfold rx ry; norm_num

/-- The realized bin has load exactly one. -/
theorem bin_load : load bin = 1 := by
  simp only [bin, load, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nsmul_eq_mul]
  simp only [Item.size, x1, x2, x3, a1, a2, a3]
  norm_num

/-- Each actual item lies in its class strictly above the proxy (class infimum), and the
remaining item is tiny (`≤ H = 1/160`). -/
theorem bin_classes : 1 / 8 < a1 ∧ a1 ≤ 251 / 2000 ∧ 1 / 134 < a2 ∧ a2 ≤ 1 / 133 ∧
    a3 ≤ 1 / 160 := by
  unfold a1 a2 a3; norm_num

/-- Actual weights: class weights for the 24 discrete items and `D · size` for the tiny item. -/
noncomputable def wtB (x : Item) : ℝ :=
  if x.size = a1 then h612 else if x.size = a2 then h869 else D * x.size

theorem bin_weight :
    weightOf wtB bin = 100715927558996451554008185926683574535675777606549751 /
      64130699868547705707652572517011300000000000000000000 := by
  have h12 : a1 ≠ a2 := by unfold a1 a2; norm_num
  have h31 : a3 ≠ a1 := by unfold a1 a3; norm_num
  have h32 : a3 ≠ a2 := by unfold a2 a3; norm_num
  simp only [weightOf, bin, List.map_append, List.map_replicate, List.sum_append,
    List.sum_replicate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nsmul_eq_mul]
  have e1 : wtB x1 = h612 := by simp [wtB, Item.size, x1]
  have e2 : wtB x2 = h869 := by simp [wtB, Item.size, x2, h12.symm]
  have e3 : wtB x3 = D * a3 := by simp [wtB, Item.size, x3, h31, h32]
  rw [e1, e2, e3]
  unfold h612 h869 D a3; norm_num

/-- The realized unit-load bin is within `7.3·10⁻¹⁹` (in particular one billionth) of `R`. -/
theorem bin_gap :
    R - weightOf wtB bin = 2318291742624454596892229 / 3209092739662316444137300000000000000000000 ∧
    R - weightOf wtB bin < 1 / 1000000000 ∧ 0 < R - weightOf wtB bin := by
  rw [bin_weight]; unfold R; norm_num

end Binding

end C94
