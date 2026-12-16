module

public import C49a.Gluing
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Growth of the chains

A positive vector gives a lower bound for the chain counts.
Monotonicity of `maxSunflowerFree` extends it to all dimensions at least 17.
-/

@[expose] public section

namespace C49aSunflower.Asymptotics

open C49aSunflower.Gluing

/-- From a periodic lower bound `C₁ * ρ^(k+1) ≤ f(15*(k+1)+2)` for all `k`, derive an all-`n`
exponential lower bound `C₂ * r^n ≤ f(n)` for `n ≥ 17`, where `r = ρ^(1/15)`. -/
theorem all_n_lower_of_chain {ρ C₁ : ℝ} (hρ : 1 ≤ ρ) (hC₁ : 0 < C₁)
    (hchain : ∀ k : ℕ, C₁ * ρ ^ (k + 1) ≤ (maxSunflowerFree (15 * (k + 1) + 2) : ℝ)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 17 ≤ n →
      C₂ * (ρ ^ ((15 : ℝ)⁻¹)) ^ n ≤ (maxSunflowerFree n : ℝ) := by
  set r : ℝ := ρ ^ ((15 : ℝ)⁻¹)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hr_ge_one : 1 ≤ r := Real.one_le_rpow hρ (by norm_num)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge_one
  have hr15 : r ^ (15 : ℕ) = ρ := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]
    norm_num
  refine ⟨C₁ / r ^ (17 : ℕ), div_pos hC₁ (pow_pos hr_pos 17), ?_⟩
  intro n hn
  set m : ℕ := (n - 2) / 15
  have hm_ge : 1 ≤ m := by omega
  set k : ℕ := m - 1
  have hk1 : k + 1 = m := by omega
  have hle_n : 15 * (k + 1) + 2 ≤ n := by omega
  have hn_le : n ≤ 15 * (k + 1) + 17 := by omega
  have hmono : (maxSunflowerFree (15 * (k + 1) + 2) : ℝ) ≤ (maxSunflowerFree n : ℝ) := by
    exact_mod_cast maxSunflowerFree_mono hle_n
  have hpow_le : r ^ n ≤ r ^ (15 * (k + 1) + 17) :=
    pow_le_pow_right₀ hr_ge_one hn_le
  have hpow_eq : r ^ (15 * (k + 1) + 17) = ρ ^ (k + 1) * r ^ (17 : ℕ) := by
    rw [pow_add, pow_mul, hr15]
  have h1 : C₁ / r ^ (17 : ℕ) * r ^ n ≤ C₁ * ρ ^ (k + 1) := by
    have hr17_pos : 0 < r ^ (17 : ℕ) := pow_pos hr_pos 17
    calc C₁ / r ^ (17 : ℕ) * r ^ n
        ≤ C₁ / r ^ (17 : ℕ) * (ρ ^ (k + 1) * r ^ (17 : ℕ)) := by
          gcongr; rw [← hpow_eq]; exact hpow_le
      _ = C₁ * ρ ^ (k + 1) := by
          field_simp [hr17_pos.ne']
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

/-- From `∀ n ≥ 17, C₂ * r^n ≤ f(n)` with `C₂ > 0, r > 0`, deduce `r ≤ sunflowerCapacity`. -/
theorem le_sunflowerCapacity_of_exp_lower {C₂ r : ℝ} (hC₂ : 0 < C₂) (hr : 0 < r)
    (hlower : ∀ n : ℕ, 17 ≤ n → C₂ * r ^ n ≤ (maxSunflowerFree n : ℝ)) :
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
    filter_upwards [Filter.eventually_ge_atTop 17] with n hn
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
    (hlower : ∀ n : ℕ, 17 ≤ n → C₂ * r ^ n ≤ (maxSunflowerFree n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop, q ^ n < (maxSunflowerFree n : ℝ) := by
  have hratio : 1 < r / q := (one_lt_div hq).mpr hqr
  have htend : Filter.Tendsto (fun n : ℕ => (r / q) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio
  have hgt : ∀ᶠ n : ℕ in Filter.atTop, C₂⁻¹ < (r / q) ^ n :=
    htend.eventually_gt_atTop C₂⁻¹
  filter_upwards [Filter.eventually_ge_atTop 17, hgt] with n hn hpow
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

end C49aSunflower.Asymptotics
