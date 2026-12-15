/-
Copyright 2026 J. P. Samar. Apache-2.0.
Continuous Step-Function Bridge for Erdős Problem #36 (C_{1b}).
Proves in Lean 4.36.0 / Mathlib (zero sorry, zero native_decide, standard axioms only) that
any discrete rational witness q : Fin N → ℕ with:
  1. ∀ i, q i ≤ D
  2. ∑ i, q i = (N / 2) * D  (with 2 ∣ N, N > 0, D > 0)
  3. ∀ k : ℤ, T(q, D, k) ≤ T_max
defines a valid continuous witness f : ℝ → ℝ with IsValidWitness f and
  ∀ x ∈ [-2, 2], OverlapInt f x ≤ (2 * T_max : ℝ) / (N * D^2).
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Erdos36UpperBound.Defs

@[expose] public section

namespace Erdos36UB

open MeasureTheory Set Finset

/-- Cell `i` of `N` equal subintervals partitioning `[-1, 1)`:
    `I_i = [-1 + 2i/N, -1 + 2(i+1)/N)`. -/
noncomputable def cellSet (N : ℕ) (i : ℕ) : Set ℝ :=
  Ico (-1 + 2 * (i : ℝ) / (N : ℝ)) (-1 + 2 * ((i : ℝ) + 1) / (N : ℝ))

lemma measurableSet_cellSet (N i : ℕ) : MeasurableSet (cellSet N i) :=
  measurableSet_Ico

lemma cellSet_subset_Icc {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    cellSet N i ⊆ Icc (-1 : ℝ) 1 := by
  intro t ht
  simp only [cellSet, Set.mem_Ico] at ht
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hi_le : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hi
  refine ⟨?_, ?_⟩
  · have : 0 ≤ 2 * (i : ℝ) / (N : ℝ) := by positivity
    linarith
  · have : 2 * ((i : ℝ) + 1) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hNpos]; linarith
    linarith

lemma cellSet_pairwise_disjoint {N : ℕ} (hN : 0 < N) :
    Pairwise (fun i j : Fin N => Disjoint (cellSet N i.val) (cellSet N j.val)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro t hti htj
  simp only [cellSet, Set.mem_Ico] at hti htj
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast hlt
    have h2 : 2 * ((i.val : ℝ) + 1) / (N : ℝ) ≤ 2 * (j.val : ℝ) / (N : ℝ) := by
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    linarith
  · have h1 : ((j.val : ℝ) + 1) ≤ (i.val : ℝ) := by exact_mod_cast hgt
    have h2 : 2 * ((j.val : ℝ) + 1) / (N : ℝ) ≤ 2 * (i.val : ℝ) / (N : ℝ) := by
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    linarith

/-- Step function `f(t) = ∑_{i : Fin N} (q i / D) * 1_{cellSet N i}(t)`. -/
noncomputable def stepFun (N D : ℕ) (q : Fin N → ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin N, (cellSet N i.val).indicator (fun _ => ((q i : ℝ) / (D : ℝ))) t

lemma measurable_stepFun (N D : ℕ) (q : Fin N → ℕ) : Measurable (stepFun N D q) := by
  unfold stepFun
  exact Finset.measurable_sum Finset.univ (fun i _ =>
    measurable_const.indicator (measurableSet_cellSet N i.val))

lemma stepFun_nonneg_le_one {N D : ℕ} (hN : 0 < N) (hD : 0 < D) (q : Fin N → ℕ)
    (hq : ∀ i, q i ≤ D) (t : ℝ) :
    0 ≤ stepFun N D q t ∧ stepFun N D q t ≤ 1 := by
  unfold stepFun
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases hex : ∃ i : Fin N, t ∈ cellSet N i.val
  · rcases hex with ⟨i0, hi0⟩
    have hsum : ∑ i : Fin N, (cellSet N i.val).indicator (fun _ => ((q i : ℝ) / (D : ℝ))) t =
        (q i0 : ℝ) / (D : ℝ) := by
      rw [Finset.sum_eq_single i0]
      · simp [Set.indicator_of_mem hi0]
      · intro j _ hji
        have hdisj := cellSet_pairwise_disjoint hN hji
        have hnot : t ∉ cellSet N j.val := Set.disjoint_right.mp hdisj hi0
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hDpos]
    exact_mod_cast hq i0
  · push_neg at hex
    have hsum : ∑ i : Fin N, (cellSet N i.val).indicator (fun _ => ((q i : ℝ) / (D : ℝ))) t = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [Set.indicator_of_notMem (hex i)]
    rw [hsum]
    exact ⟨le_refl 0, zero_le_one⟩

lemma stepFun_eq_zero_of_notMem {N D : ℕ} (hN : 0 < N) (q : Fin N → ℕ) {t : ℝ}
    (ht : t ∉ Icc (-1 : ℝ) 1) : stepFun N D q t = 0 := by
  unfold stepFun
  apply Finset.sum_eq_zero
  intro i _
  have hnot : t ∉ cellSet N i.val := fun hm => ht (cellSet_subset_Icc hN i.isLt hm)
  simp [Set.indicator_of_notMem hnot]

lemma volume_cellSet {N i : ℕ} (hN : 0 < N) :
    (volume (cellSet N i)).toReal = 2 / (N : ℝ) := by
  unfold cellSet
  rw [Real.volume_Ico, ENNReal.toReal_ofReal]
  · ring
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have : (-1 + 2 * ((i : ℝ) + 1) / (N : ℝ)) - (-1 + 2 * (i : ℝ) / (N : ℝ)) = 2 / (N : ℝ) := by ring
    rw [this]; positivity

private lemma local_integrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma local_integral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (local_integrable_finset_sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma integral_stepFun {N D : ℕ} (hN : 0 < N) (hD : 0 < D) (q : Fin N → ℕ)
    (hmass : 2 * (∑ i : Fin N, q i) = N * D) :
    ∫ t in Icc (-1 : ℝ) 1, stepFun N D q t = 1 := by
  unfold stepFun
  rw [local_integral_finset_sum]
  · have hterm : ∀ i : Fin N,
        ∫ t in Icc (-1 : ℝ) 1, (cellSet N i.val).indicator (fun _ => (q i : ℝ) / (D : ℝ)) t =
        ((q i : ℝ) / (D : ℝ)) * (2 / (N : ℝ)) := by
      intro i
      rw [integral_indicator (measurableSet_cellSet N i.val)]
      rw [Measure.restrict_restrict (measurableSet_cellSet N i.val)]
      rw [inter_eq_self_of_subset_left (cellSet_subset_Icc hN i.isLt)]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_cellSet hN, mul_comm]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hcast : (2 : ℝ) * (∑ i : Fin N, (q i : ℝ)) = (N : ℝ) * (D : ℝ) := by
      exact_mod_cast hmass
    field_simp
    linarith
  · intro i _
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator (measurableSet_cellSet N i.val)

/-- Discrete integer overlap `T(q, D, k) = ∑_{i, j : Fin N, j - i = k} q_i * (D - q_j)`. -/
def discreteOverlap (N D : ℕ) (q : Fin N → ℕ) (k : ℤ) : ℕ :=
  ∑ i : Fin N, ∑ j : Fin N, if (j.val : ℤ) - (i.val : ℤ) = k then q i * (D - q j) else 0

/-- Exact measure of `cellSet N i ∩ {t | t + x ∈ cellSet N j}` for `k = ⌊N*x/2⌋`, `θ = N*x/2 - k`. -/
lemma volume_cell_inter_shift {N i j : ℕ} (hN : 0 < N) (x : ℝ) :
    let k : ℤ := ⌊(N : ℝ) * x / 2⌋
    let θ : ℝ := (N : ℝ) * x / 2 - (k : ℝ)
    (volume (cellSet N i ∩ (fun t => t + x) ⁻¹' cellSet N j)).toReal =
      if (j : ℤ) - (i : ℤ) = k then (2 / (N : ℝ)) * (1 - θ)
      else if (j : ℤ) - (i : ℤ) = k + 1 then (2 / (N : ℝ)) * θ
      else 0 := by
  intro k θ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  have hx_eq : x = (2 / (N : ℝ)) * ((k : ℝ) + θ) := by
    have : (k : ℝ) + θ = (N : ℝ) * x / 2 := by ring
    rw [this]; field_simp
  have hpre : (fun t => t + x) ⁻¹' cellSet N j =
      Ico (-1 + 2 * (j : ℝ) / (N : ℝ) - x) (-1 + 2 * ((j : ℝ) + 1) / (N : ℝ) - x) := by
    ext t; simp only [Set.mem_preimage, cellSet, Set.mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre, cellSet, Set.Ico_inter_Ico, Real.volume_Ico]
  set a1 := -1 + 2 * (i : ℝ) / (N : ℝ)
  set b1 := -1 + 2 * ((i : ℝ) + 1) / (N : ℝ)
  set a2 := -1 + 2 * (j : ℝ) / (N : ℝ) - x
  set b2 := -1 + 2 * ((j : ℝ) + 1) / (N : ℝ) - x
  set diff : ℤ := (j : ℤ) - (i : ℤ)
  have hdiff_cast : (diff : ℝ) = (j : ℝ) - (i : ℝ) := by push_cast [diff]; ring
  have ha2_sub_a1 : a2 - a1 = (2 / (N : ℝ)) * ((diff : ℝ) - (k : ℝ) - θ) := by
    simp only [a1, a2, hx_eq, hdiff_cast]; ring
  have hb1_sub_a2 : b1 - a2 = (2 / (N : ℝ)) * (1 - ((diff : ℝ) - (k : ℝ) - θ)) := by
    simp only [b1, a2, hx_eq, hdiff_cast]; ring
  have hb2_sub_a1 : b2 - a1 = (2 / (N : ℝ)) * (1 + ((diff : ℝ) - (k : ℝ) - θ)) := by
    simp only [b2, a1, hx_eq, hdiff_cast]; ring
  have h2N : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  split_ifs with h1 h2
  · have hdk : (diff : ℝ) = (k : ℝ) := by exact_mod_cast h1
    have hdiff_le : (2 / (N : ℝ)) * ((diff : ℝ) - (k : ℝ) - θ) ≤ 0 := by
      rw [hdk]; exact mul_nonpos_of_nonneg_of_nonpos h2N.le (by linarith)
    have hmax : max a1 a2 = a1 := max_eq_left (by linarith [ha2_sub_a1])
    have hmin : min b1 b2 = b2 := min_eq_right (by
      have : b2 - b1 = a2 - a1 := by simp only [a1, a2, b1, b2]; ring
      linarith [ha2_sub_a1])
    have hnn : 0 ≤ (2 / (N : ℝ)) * (1 + ((k : ℝ) - (k : ℝ) - θ)) :=
      mul_nonneg h2N.le (by linarith)
    rw [hmax, hmin, hb2_sub_a1, hdk, ENNReal.toReal_ofReal hnn]
    ring
  · have hdk : (diff : ℝ) = (k : ℝ) + 1 := by exact_mod_cast h2
    have hdiff_ge : 0 ≤ (2 / (N : ℝ)) * ((diff : ℝ) - (k : ℝ) - θ) := by
      rw [hdk]; exact mul_nonneg h2N.le (by linarith)
    have hmax : max a1 a2 = a2 := max_eq_right (by linarith [ha2_sub_a1])
    have hmin : min b1 b2 = b1 := min_eq_left (by
      have : b2 - b1 = a2 - a1 := by simp only [a1, a2, b1, b2]; ring
      linarith [ha2_sub_a1])
    have hnn : 0 ≤ (2 / (N : ℝ)) * (1 - ((k : ℝ) + 1 - (k : ℝ) - θ)) :=
      mul_nonneg h2N.le (by linarith)
    rw [hmax, hmin, hb1_sub_a2, hdk, ENNReal.toReal_ofReal hnn]
    ring
  · have hle : min b1 b2 - max a1 a2 ≤ 0 := by
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hdle : (diff : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (show diff ≤ k - 1 by omega)
        have hba : b2 - a1 ≤ 0 := by
          rw [hb2_sub_a1]; exact mul_nonpos_of_nonneg_of_nonpos h2N.le (by linarith)
        linarith [min_le_right b1 b2, le_max_left a1 a2]
      · have hdge : (k : ℝ) + 2 ≤ (diff : ℝ) := by exact_mod_cast (show k + 2 ≤ diff by omega)
        have hba : b1 - a2 ≤ 0 := by
          rw [hb1_sub_a2]; exact mul_nonpos_of_nonneg_of_nonpos h2N.le (by linarith)
        linarith [min_le_left b1 b2, le_max_right a1 a2]
    rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero]

/-- Master Step-Function Upper Bound Bridge:
    If `q : Fin N → ℕ` satisfies bounds, exact mass, and `∀ k, discreteOverlap N D q k ≤ T_max`,
    then `stepFun N D q` is a valid continuous witness with `OverlapInt ≤ 2 * T_max / (N * D^2)`. -/
theorem stepFun_overlap_le {N D T_max : ℕ} (hN : 0 < N) (hD : 0 < D) (q : Fin N → ℕ)
    (hq : ∀ i, q i ≤ D)
    (hT : ∀ k : ℤ, discreteOverlap N D q k ≤ T_max) (x : ℝ) :
    OverlapInt (stepFun N D q) x ≤ (2 * (T_max : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) := by
  set f := stepFun N D q
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  -- Complement on [-1, 1) equals ∑_j ((D - q j)/D) * 1_{cellSet N j} a.e. (differs only at single point {1})!
  set g_step : ℝ → ℝ := fun y => ∑ j : Fin N, (cellSet N j.val).indicator (fun _ => ((D - q j : ℕ) : ℝ) / (D : ℝ)) y
  have hae_g : ∀ᵐ t ∂(volume.restrict (Icc (-1 : ℝ) 1)),
      f t * complement f (t + x) = f t * g_step (t + x) := by
    have hnull : volume ({1 - x} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with t ht
    have htx_ne : t + x ≠ 1 := by
      intro heq; apply ht; simp only [mem_singleton_iff]; linarith
    congr 1
    unfold complement g_step
    by_cases hmem : t + x ∈ Icc (-1 : ℝ) 1
    · rw [if_pos hmem]
      have hico : t + x ∈ Ico (-1 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 htx_ne⟩
      -- Find unique cell j0 containing t + x
      set idx_real : ℝ := (N : ℝ) * (t + x + 1) / 2
      have hidx_nn : 0 ≤ idx_real := by
        simp only [idx_real]; exact div_nonneg (mul_nonneg hNpos.le (by linarith [hico.1])) (by norm_num)
      have hidx_lt : idx_real < (N : ℝ) := by
        simp only [idx_real]; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have : t + x + 1 < 2 := by linarith [hico.2]
        exact mul_lt_mul_of_pos_left this hNpos
      set j0_nat : ℕ := ⌊idx_real⌋₊
      have hj0_lt : j0_nat < N := by
        rw [Nat.floor_lt hidx_nn]; exact hidx_lt
      set j0 : Fin N := ⟨j0_nat, hj0_lt⟩
      have hj0_mem : t + x ∈ cellSet N j0.val := by
        simp only [cellSet, Set.mem_Ico, j0]
        have hfl1 : (j0_nat : ℝ) ≤ idx_real := Nat.floor_le hidx_nn
        have hfl2 : idx_real < (j0_nat : ℝ) + 1 := Nat.lt_floor_add_one idx_real
        constructor
        · have : 2 * (j0_nat : ℝ) / (N : ℝ) ≤ t + x + 1 := by
            rw [div_le_iff₀ hNpos]; simp only [idx_real] at hfl1; linarith
          linarith
        · have : t + x + 1 < 2 * ((j0_nat : ℝ) + 1) / (N : ℝ) := by
            rw [lt_div_iff₀ hNpos]; simp only [idx_real] at hfl2; linarith
          linarith
      have hf_val : f (t + x) = (q j0 : ℝ) / (D : ℝ) := by
        simp only [f, stepFun]
        rw [Finset.sum_eq_single j0]
        · simp [Set.indicator_of_mem hj0_mem]
        · intro j _ hji
          simp [Set.indicator_of_notMem (Set.disjoint_right.mp (cellSet_pairwise_disjoint hN hji) hj0_mem)]
        · intro h; exact absurd (Finset.mem_univ j0) h
      have hg_val : ∑ j : Fin N, (cellSet N j.val).indicator (fun _ => ((D - q j : ℕ) : ℝ) / (D : ℝ)) (t + x) =
          ((D - q j0 : ℕ) : ℝ) / (D : ℝ) := by
        rw [Finset.sum_eq_single j0]
        · simp [Set.indicator_of_mem hj0_mem]
        · intro j _ hji
          simp [Set.indicator_of_notMem (Set.disjoint_right.mp (cellSet_pairwise_disjoint hN hji) hj0_mem)]
        · intro h; exact absurd (Finset.mem_univ j0) h
      rw [hf_val, hg_val, Nat.cast_sub (hq j0)]
      field_simp
    · rw [if_neg hmem]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hnot : t + x ∉ cellSet N j.val := fun hm => hmem (cellSet_subset_Icc hN j.isLt hm)
      simp [Set.indicator_of_notMem hnot]
  unfold OverlapInt
  rw [integral_congr_ae hae_g]
  -- Expand f * g_step into double sum of cell indicators
  have hprod : ∀ t : ℝ, f t * g_step (t + x) =
      ∑ i : Fin N, ∑ j : Fin N,
        (cellSet N i.val ∩ (fun s => s + x) ⁻¹' cellSet N j.val).indicator
          (fun _ => ((q i : ℝ) / (D : ℝ)) * (((D - q j : ℕ) : ℝ) / (D : ℝ))) t := by
    intro t
    simp only [f, stepFun, g_step]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    by_cases hi : t ∈ cellSet N i.val <;> by_cases hj : t + x ∈ cellSet N j.val <;>
      simp [Set.indicator, hi, hj]
  simp_rw [hprod]
  have hint_ij : ∀ i j : Fin N,
      IntegrableOn (fun t => (cellSet N i.val ∩ (fun s => s + x) ⁻¹' cellSet N j.val).indicator
        (fun _ => ((q i : ℝ) / (D : ℝ)) * (((D - q j : ℕ) : ℝ) / (D : ℝ))) t) (Icc (-1 : ℝ) 1) := by
    intro i j
    have hm : MeasurableSet (cellSet N i.val ∩ (fun s => s + x) ⁻¹' cellSet N j.val) :=
      (measurableSet_cellSet N i.val).inter ((measurable_id.add_const x) (measurableSet_cellSet N j.val))
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator hm
  rw [local_integral_finset_sum _ (fun i _ => local_integrable_finset_sum _ (fun j _ => hint_ij i j))]
  simp_rw [local_integral_finset_sum _ (fun j _ => hint_ij _ j)]
  set k : ℤ := ⌊(N : ℝ) * x / 2⌋
  set θ : ℝ := (N : ℝ) * x / 2 - (k : ℝ)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ ≤ 1 := (Int.fract_lt_one _).le
  have hterm : ∀ i j : Fin N,
      ∫ t in Icc (-1 : ℝ) 1,
        (cellSet N i.val ∩ (fun s => s + x) ⁻¹' cellSet N j.val).indicator
          (fun _ => ((q i : ℝ) / (D : ℝ)) * (((D - q j : ℕ) : ℝ) / (D : ℝ))) t =
      (((q i : ℝ) * ((D - q j : ℕ) : ℝ)) / (D : ℝ) ^ 2) *
        (if (j.val : ℤ) - (i.val : ℤ) = k then (2 / (N : ℝ)) * (1 - θ)
         else if (j.val : ℤ) - (i.val : ℤ) = k + 1 then (2 / (N : ℝ)) * θ
         else 0) := by
    intro i j
    have hm : MeasurableSet (cellSet N i.val ∩ (fun s => s + x) ⁻¹' cellSet N j.val) :=
      (measurableSet_cellSet N i.val).inter ((measurable_id.add_const x) (measurableSet_cellSet N j.val))
    rw [integral_indicator hm, Measure.restrict_restrict hm]
    have hsub : cellSet N i.val ∩ (fun s => s + x) ⁻¹' cellSet N j.val ⊆ Icc (-1 : ℝ) 1 :=
      inter_subset_left.trans (cellSet_subset_Icc hN i.isLt)
    rw [inter_eq_self_of_subset_left hsub, setIntegral_const, smul_eq_mul, Measure.real_def]
    rw [volume_cell_inter_shift hN x, mul_comm]
    congr 1; ring
  simp_rw [hterm]
  -- Split into convex combination (1 - θ) * T(k) + θ * T(k + 1)
  have hconv :
      (∑ i : Fin N, ∑ j : Fin N,
        (((q i : ℝ) * ((D - q j : ℕ) : ℝ)) / (D : ℝ) ^ 2) *
          (if (j.val : ℤ) - (i.val : ℤ) = k then (2 / (N : ℝ)) * (1 - θ)
           else if (j.val : ℤ) - (i.val : ℤ) = k + 1 then (2 / (N : ℝ)) * θ
           else 0)) =
      (1 - θ) * ((2 * (discreteOverlap N D q k : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2)) +
      θ * ((2 * (discreteOverlap N D q (k + 1) : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2)) := by
    unfold discreteOverlap
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases h1 : (j.val : ℤ) - (i.val : ℤ) = k
    · simp only [h1, ↓reduceIte]
      have hne : ¬ (k = k + 1) := by omega
      simp only [hne, ↓reduceIte]; ring
    · by_cases h2 : (j.val : ℤ) - (i.val : ℤ) = k + 1
      · simp only [h2, ↓reduceIte]
        have hne : ¬ (k + 1 = k) := by omega
        simp only [hne, ↓reduceIte]; ring
      · simp only [h1, h2, ↓reduceIte]; ring
  rw [hconv]
  have hTk : (2 * (discreteOverlap N D q k : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) ≤
      (2 * (T_max : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (D : ℝ)))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hT k)) (by norm_num)
  have hTk1 : (2 * (discreteOverlap N D q (k + 1) : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) ≤
      (2 * (T_max : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) := by
    apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg (D : ℝ)))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hT (k + 1))) (by norm_num)
  let C : ℝ := (2 * (T_max : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2)
  have hcomb1 : (1 - θ) * ((2 * (discreteOverlap N D q k : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2)) ≤
      (1 - θ) * C := mul_le_mul_of_nonneg_left hTk (sub_nonneg.mpr hθ1)
  have hcomb2 : θ * ((2 * (discreteOverlap N D q (k + 1) : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2)) ≤
      θ * C := mul_le_mul_of_nonneg_left hTk1 hθ0
  calc (1 - θ) * ((2 * (discreteOverlap N D q k : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2)) +
        θ * ((2 * (discreteOverlap N D q (k + 1) : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2))
      ≤ (1 - θ) * C + θ * C := add_le_add hcomb1 hcomb2
    _ = C := by ring

end Erdos36UB

end
