module

public import C49a.Gluing
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Growth of the chains

A positive eigenvector gives a lower bound for the chain counts.
Monotonicity of `maxSunflowerFree` extends it to all dimensions at least 26.
-/

@[expose] public section

namespace C49aSunflower.Asymptotics

open C49aSunflower.Gluing

/-- Exact real Perron root of a positive `2 × 2` matrix `[[a, b], [c, d]]`. -/
noncomputable def perron2x2 (a b c d : ℝ) : ℝ :=
  (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2

theorem perron2x2_gt_a {a b c d : ℝ} (hb : 0 < b) (hc : 0 < c) :
    a < perron2x2 a b c d := by
  unfold perron2x2
  have hdisc : (a - d) ^ 2 < (a - d) ^ 2 + 4 * b * c := by nlinarith
  have hsq : |a - d| < Real.sqrt ((a - d) ^ 2 + 4 * b * c) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have habs : a - d ≤ |a - d| := le_abs_self (a - d)
  linarith

theorem perron2x2_charEq (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (perron2x2 a b c d - a) * (perron2x2 a b c d - d) = b * c := by
  unfold perron2x2
  have hnn : 0 ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [sq_nonneg (a - d)]
  have hsq : (Real.sqrt ((a - d) ^ 2 + 4 * b * c)) ^ 2 = (a - d) ^ 2 + 4 * b * c :=
    Real.sq_sqrt hnn
  nlinarith

/-- Exact eigenvector induction for a positive `2 × 2` matrix `[[a, b], [c, d]]`. -/
theorem matrix_vec_lower_bound {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (v : ℕ → ℝ × ℝ)
    (hv0_1 : 0 < (v 0).1) (hv0_2 : 0 < (v 0).2)
    (hstep : ∀ k, v (k + 1) = (a * (v k).1 + b * (v k).2, c * (v k).1 + d * (v k).2)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ, C₁ * (perron2x2 a b c d) ^ (k + 1) ≤ (v k).1 + (v k).2 := by
  set ρ := perron2x2 a b c d
  have hρ_gt_a : a < ρ := perron2x2_gt_a hb hc
  have hρ_pos : 0 < ρ := lt_trans ha hρ_gt_a
  set w₀ : ℝ := b
  set w₁ : ℝ := ρ - a
  have hw₀ : 0 < w₀ := hb
  have hw₁ : 0 < w₁ := sub_pos.mpr hρ_gt_a
  have hchar : (ρ - a) * (ρ - d) = b * c := perron2x2_charEq a b c d hb.le hc.le
  have heig0 : a * w₀ + b * w₁ = ρ * w₀ := by ring
  have heig1 : c * w₀ + d * w₁ = ρ * w₁ := by
    have : c * b = (ρ - a) * (ρ - d) := by linarith
    dsimp [w₀, w₁]
    nlinarith
  set c₀ : ℝ := min ((v 0).1 / w₀) ((v 0).2 / w₁)
  have hc₀ : 0 < c₀ := lt_min (div_pos hv0_1 hw₀) (div_pos hv0_2 hw₁)
  have hbound : ∀ k : ℕ,
      c₀ * ρ ^ k * w₀ ≤ (v k).1 ∧ c₀ * ρ ^ k * w₁ ≤ (v k).2 := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      constructor
      · have h1 : c₀ ≤ (v 0).1 / w₀ := min_le_left _ _
        exact (le_div_iff₀ hw₀).mp h1
      · have h2 : c₀ ≤ (v 0).2 / w₁ := min_le_right _ _
        exact (le_div_iff₀ hw₁).mp h2
    | succ k ih =>
      rw [hstep k]
      constructor
      · calc c₀ * ρ ^ (k + 1) * w₀
            = c₀ * ρ ^ k * (ρ * w₀) := by ring
          _ = c₀ * ρ ^ k * (a * w₀ + b * w₁) := by rw [heig0]
          _ = a * (c₀ * ρ ^ k * w₀) + b * (c₀ * ρ ^ k * w₁) := by ring
          _ ≤ a * (v k).1 + b * (v k).2 := by
              nlinarith [ih.1, ih.2]
      · calc c₀ * ρ ^ (k + 1) * w₁
            = c₀ * ρ ^ k * (ρ * w₁) := by ring
          _ = c₀ * ρ ^ k * (c * w₀ + d * w₁) := by rw [heig1]
          _ = c * (c₀ * ρ ^ k * w₀) + d * (c₀ * ρ ^ k * w₁) := by ring
          _ ≤ c * (v k).1 + d * (v k).2 := by
              nlinarith [ih.1, ih.2]
  refine ⟨c₀ * (w₀ + w₁) / ρ, div_pos (mul_pos hc₀ (add_pos hw₀ hw₁)) hρ_pos, ?_⟩
  intro k
  have hk := hbound k
  have hmul : c₀ * (w₀ + w₁) / ρ * ρ ^ (k + 1) = c₀ * ρ ^ k * w₀ + c₀ * ρ ^ k * w₁ := by
    rw [pow_succ]
    field_simp [hρ_pos.ne']
  linarith [hk.1, hk.2]

/-- From a periodic lower bound `C₁ * ρ^(k+1) ≤ f(52*(k+1)+2)` for all `k`, derive an all-`n`
exponential lower bound `C₂ * r^n ≤ f(n)` for `n ≥ 26`, where `r = ρ^(1/24)`. -/
theorem all_n_lower_of_chain {ρ C₁ : ℝ} (hρ : 1 ≤ ρ) (hC₁ : 0 < C₁)
    (hchain : ∀ k : ℕ, C₁ * ρ ^ (k + 1) ≤ (maxSunflowerFree (24 * (k + 1) + 2) : ℝ)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 26 ≤ n →
      C₂ * (ρ ^ ((24 : ℝ)⁻¹)) ^ n ≤ (maxSunflowerFree n : ℝ) := by
  set r : ℝ := ρ ^ ((24 : ℝ)⁻¹)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hr_ge_one : 1 ≤ r := Real.one_le_rpow hρ (by norm_num)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge_one
  have hr24 : r ^ (24 : ℕ) = ρ := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    norm_num
  refine ⟨C₁ / r ^ (26 : ℕ), div_pos hC₁ (pow_pos hr_pos 26), ?_⟩
  intro n hn
  set m : ℕ := (n - 2) / 24
  have hm_ge : 1 ≤ m := by omega
  set k : ℕ := m - 1
  have hk1 : k + 1 = m := by omega
  have hle_n : 24 * (k + 1) + 2 ≤ n := by omega
  have hn_le : n ≤ 24 * (k + 1) + 26 := by omega
  have hmono : (maxSunflowerFree (24 * (k + 1) + 2) : ℝ) ≤ (maxSunflowerFree n : ℝ) := by
    exact_mod_cast maxSunflowerFree_mono hle_n
  have hpow_le : r ^ n ≤ r ^ (24 * (k + 1) + 26) :=
    pow_le_pow_right₀ hr_ge_one hn_le
  have hpow_eq : r ^ (24 * (k + 1) + 26) = ρ ^ (k + 1) * r ^ (26 : ℕ) := by
    rw [pow_add, pow_mul, hr24]
  have h1 : C₁ / r ^ (26 : ℕ) * r ^ n ≤ C₁ * ρ ^ (k + 1) := by
    have hr26_pos : 0 < r ^ (26 : ℕ) := pow_pos hr_pos 26
    calc C₁ / r ^ (26 : ℕ) * r ^ n
        ≤ C₁ / r ^ (26 : ℕ) * (ρ ^ (k + 1) * r ^ (26 : ℕ)) := by
          gcongr; rw [← hpow_eq]; exact hpow_le
      _ = C₁ * ρ ^ (k + 1) := by
          field_simp [hr26_pos.ne']
  exact le_trans h1 (le_trans (hchain k) hmono)

/-- Pointwise bounds `0 ≤ f(n)^(1/n) ≤ 2` for all `n : ℕ`. -/
theorem capacitySeq_le_two (n : ℕ) :
    (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹) ≤ 2 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle : (maxSunflowerFree n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast maxSunflowerFree_le_two_pow n
    calc (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹)
        ≤ ((2 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle (inv_nonneg.mpr hn_pos.le)
      _ = (2 : ℝ) ^ ((n : ℝ) * (n : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = 2 := by
          rw [mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

theorem capacitySeq_nonneg (n : ℕ) :
    0 ≤ (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- From `∀ n ≥ 26, C₂ * r^n ≤ f(n)` with `C₂ > 0, r > 0`, deduce `r ≤ sunflowerCapacity`. -/
theorem le_sunflowerCapacity_of_exp_lower {C₂ r : ℝ} (hC₂ : 0 < C₂) (hr : 0 < r)
    (hlower : ∀ n : ℕ, 26 ≤ n → C₂ * r ^ n ≤ (maxSunflowerFree n : ℝ)) :
    r ≤ sunflowerCapacity := by
  unfold sunflowerCapacity
  have h_tendsto : Filter.Tendsto (fun n : ℕ => C₂ ^ ((n : ℝ)⁻¹) * r) Filter.atTop (nhds r) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ => C₂ ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds (C₂ ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hC₂.ne').tendsto.comp h1
    simpa [Real.rpow_zero] using h2.mul_const r
  have h_ev : ∀ᶠ n : ℕ in Filter.atTop,
      C₂ ^ ((n : ℝ)⁻¹) * r ≤ (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 26] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h_eq : C₂ ^ ((n : ℝ)⁻¹) * r = (C₂ * r ^ n) ^ ((n : ℝ)⁻¹) := by
      rw [Real.mul_rpow hC₂.le (pow_nonneg hr.le n)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    rw [h_eq]
    exact Real.rpow_le_rpow (mul_nonneg hC₂.le (pow_nonneg hr.le n))
      (hlower n hn) (inv_nonneg.mpr hn_pos.le)
  have h_bdd_seq : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹)) :=
    ⟨2, Filter.eventually_map.mpr (Filter.Eventually.of_forall capacitySeq_le_two)⟩
  have h_cobdd_lo : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => C₂ ^ ((n : ℝ)⁻¹) * r) :=
    h_tendsto.isBoundedUnder_ge.isCoboundedUnder_le
  calc r = Filter.limsup (fun n : ℕ => C₂ ^ ((n : ℝ)⁻¹) * r) Filter.atTop :=
        h_tendsto.limsup_eq.symm
    _ ≤ Filter.limsup (fun n : ℕ => (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop :=
        Filter.limsup_le_limsup h_ev h_cobdd_lo h_bdd_seq

/-- Eventual strict exceedance `recordBound ^ n < f(n)` whenever `0 < q < r` and `C₂ * r^n ≤ f(n)`. -/
theorem eventually_pow_lt_maxSunflowerFree {C₂ r q : ℝ} (hC₂ : 0 < C₂) (hq : 0 < q) (hqr : q < r)
    (hlower : ∀ n : ℕ, 26 ≤ n → C₂ * r ^ n ≤ (maxSunflowerFree n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, q ^ n < (maxSunflowerFree n : ℝ) := by
  have hratio : 1 < r / q := (one_lt_div hq).mpr hqr
  have htend : Filter.Tendsto (fun n : ℕ => (r / q) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  have hgt : ∀ᶠ n : ℕ in Filter.atTop, C₂⁻¹ < (r / q) ^ n :=
    htend.eventually_gt_atTop C₂⁻¹
  filter_upwards [Filter.eventually_ge_atTop 26, hgt] with n hn hpow
  have hqn : 0 < q ^ n := pow_pos hq n
  have h1 : q ^ n < C₂ * r ^ n := by
    rw [div_pow] at hpow
    have hmul : C₂ * C₂⁻¹ < C₂ * (r ^ n / q ^ n) := mul_lt_mul_of_pos_left hpow hC₂
    rw [mul_inv_cancel₀ hC₂.ne'] at hmul
    have h2 : 1 * q ^ n < C₂ * (r ^ n / q ^ n) * q ^ n := mul_lt_mul_of_pos_right hmul hqn
    have h3 : C₂ * (r ^ n / q ^ n) * q ^ n = C₂ * r ^ n := by
      field_simp [hqn.ne']
    linarith
  exact lt_of_lt_of_le h1 (hlower n hn)

/-! ### Comparison with the rational bound -/

theorem recordBound_pow24_lt_transferPerronRoot :
    recordBound ^ (24 : ℕ) < transferPerronRoot := by
  have hsq : (2 * recordBound ^ (24 : ℕ) - (26499 + 26499)) ^ 2 <
      ((26499 : ℝ) - 26499) ^ 2 + 4 * 16046 * 36686 := by
    norm_num [recordBound]
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  unfold transferPerronRoot
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith [lt_of_le_of_lt (le_abs_self _) hsqrt]

theorem recordBound_lt_transferPerronRoot_rpow :
    recordBound < transferPerronRoot ^ ((24 : ℝ)⁻¹) := by
  have hq_nn : 0 ≤ recordBound := by unfold recordBound; positivity
  have hρ_pos : 0 < transferPerronRoot := by
    have := recordBound_pow24_lt_transferPerronRoot
    exact lt_of_le_of_lt (pow_nonneg hq_nn 24) this
  have h := Real.rpow_lt_rpow (pow_nonneg hq_nn 24) recordBound_pow24_lt_transferPerronRoot
    (by norm_num : (0 : ℝ) < (24 : ℝ)⁻¹)
  have hlhs : (recordBound ^ (24 : ℕ)) ^ ((24 : ℝ)⁻¹) = recordBound := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn]
    norm_num
  rwa [hlhs] at h

/-- The capacity bound depends only on the dimension and the four port counts. -/
theorem targetStatement_of_block26 {β : Type*} [Fintype β] [DecidableEq β]
    (B : TwoPortBlock β) (hcard : Fintype.card β = 26)
    (h00 : B.portCount false false = 16046)
    (h01 : B.portCount false true = 26499)
    (h10 : B.portCount true false = 26499)
    (h11 : B.portCount true true = 36686) :
    transferPerronRoot ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity ∧
    recordBound < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, recordBound ^ n < (maxSunflowerFree n : ℝ) := by
  let vR : ℕ → ℝ × ℝ := fun k => (((chainVec B k).1 : ℝ), ((chainVec B k).2 : ℝ))
  have hv0_1 : 0 < (vR 0).1 := by
    simp [vR, chainVec, h00, h01]
  have hv0_2 : 0 < (vR 0).2 := by
    simp [vR, chainVec, h10, h11]
  have hstep : ∀ k, vR (k + 1) =
      ((26499 : ℝ) * (vR k).1 + (16046 : ℝ) * (vR k).2,
       (36686 : ℝ) * (vR k).1 + (26499 : ℝ) * (vR k).2) := by
    intro k
    simp [vR, chainVec, h00, h01, h10, h11]
  obtain ⟨C₁, hC₁, hchain_v⟩ := matrix_vec_lower_bound
    (by norm_num : (0 : ℝ) < 26499)
    (by norm_num : (0 : ℝ) < 16046)
    (by norm_num : (0 : ℝ) < 36686)
    (by norm_num : (0 : ℝ) < 26499)
    vR hv0_1 hv0_2 hstep
  have hperron_eq : perron2x2 26499 16046 36686 26499 = transferPerronRoot :=
    rfl
  rw [hperron_eq] at hchain_v
  have hchain : ∀ k : ℕ,
      C₁ * transferPerronRoot ^ (k + 1) ≤ (maxSunflowerFree (24 * (k + 1) + 2) : ℝ) := by
    intro k
    have hnat := chainVec_sum_le_maxSunflowerFree (m := 24) B (by omega) k
    have hreal : ((chainVec B k).1 : ℝ) + ((chainVec B k).2 : ℝ) ≤
        (maxSunflowerFree (24 * (k + 1) + 2) : ℝ) := by
      exact_mod_cast hnat
    exact le_trans (hchain_v k) hreal
  have hρ_ge1 : 1 ≤ transferPerronRoot := by
    have h := perron2x2_gt_a (a := (26499 : ℝ)) (b := 16046) (c := 36686)
      (d := 26499) (by norm_num) (by norm_num)
    rw [hperron_eq] at h
    linarith
  obtain ⟨C₂, hC₂, hall_n⟩ := all_n_lower_of_chain hρ_ge1 hC₁ hchain
  have hr_pos : 0 < transferPerronRoot ^ ((24 : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hρ_ge1) _
  have hcap : transferPerronRoot ^ ((24 : ℝ)⁻¹) ≤ sunflowerCapacity :=
    le_sunflowerCapacity_of_exp_lower hC₂ hr_pos hall_n
  have hlt_r : recordBound < transferPerronRoot ^ ((24 : ℝ)⁻¹) :=
    recordBound_lt_transferPerronRoot_rpow
  have hq_pos : 0 < recordBound := by unfold recordBound; positivity
  exact ⟨hcap, lt_of_lt_of_le hlt_r hcap,
    eventually_pow_lt_maxSunflowerFree hC₂ hq_pos hlt_r hall_n⟩

end C49aSunflower.Asymptotics
