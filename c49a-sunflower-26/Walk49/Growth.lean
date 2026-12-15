import Vector
namespace Walk49
open C49aSunflower C49aSunflower.Asymptotics
set_option maxHeartbeats 20000000
theorem oneStep (n : ℕ) (i : State) :
    count M finish n (hop i) ≤ count M finish (n+1) i := by
  conv_rhs => rw [count]
  refine le_trans (Nat.le_mul_of_pos_left _ (goodHop i)) ?_
  exact Finset.single_le_sum (f := fun j => M i j * count M finish n j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (hop i))

theorem base (i : State) : 1 ≤ count M finish 6 i := by
  have h := oneStep 0 (hop (hop (hop (hop (hop i)))))
  have h := h.trans (oneStep 1 (hop (hop (hop (hop i)))))
  have h := h.trans (oneStep 2 (hop (hop (hop i))))
  have h := h.trans (oneStep 3 (hop (hop i)))
  have h := h.trans (oneStep 4 (hop i))
  have h := h.trans (oneStep 5 i)
  change finish (hop (hop (hop (hop (hop (hop i)))))) ≤ count M finish 6 i at h
  rw [atEnd] at h
  exact h

theorem grow (n : ℕ) (i : State) :
    rho ^ n * w i ≤ 10^38 * (count M finish (n+6) i : ℝ) := by
  induction n generalizing i with
  | zero => 
    have ha : w i ≤ (10:ℝ)^38 := by unfold w; exact_mod_cast goodVec i
    have hb : (1:ℝ) ≤ (count M finish 6 i : ℝ) := by exact_mod_cast base i
    rw [pow_zero, one_mul]
    exact ha.trans (le_mul_of_one_le_right (by positivity) hb)
  | succ n ih =>
    have pos : 0 ≤ rho := by norm_num [rho,numer]
    calc
      _ = rho ^ n * (rho * w i) := by ring
      _ ≤ rho ^ n * (∑ j, (M i j : ℝ) * w j) :=
        mul_le_mul_of_nonneg_left (subeigen i) (pow_nonneg pos _)
      _ = ∑ j, (M i j : ℝ) * (rho ^ n * w j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ ∑ j, (M i j : ℝ) * (10^38 * (count M finish (n+6) j : ℝ)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (by positivity)
      _ = _ := by
        conv_rhs => rw [count]
        push_cast
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

/-- The only construction-specific hypotheses are the one-block condition and edge sizes. -/
theorem capacity {B : Type} [Fintype B] [DecidableEq B] (width : Fintype.card B = 24)
    (E : Edges State State B) (h : Layer allowed allowed E)
    (sizes : ∀ i j, (E i j).card = M i j) :
    q < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, q ^ n < (maxSunflowerFree n : ℝ) := by
  have hr : 1 ≤ rho := by norm_num [rho,numer]
  have hr0 : 0 < rho := by linarith
  have chain (k : ℕ) : (1/rho^6)*rho^(k+1) ≤ (maxSunflowerFree (24*(k+1)+2) : ℝ) := by
    have h3 : (count M finish (k+1) 1 : ℝ) ≤ (maxSunflowerFree (24*(k+1)+2) : ℝ) := by
      exact_mod_cast (Nat.le_add_left _ _).trans (walk_bound width E h sizes (k+1))
    apply le_trans _ h3
    have pos (l : ℕ) : 1 ≤ count M finish l 1 := by
      induction l with
      | zero => rw [count]; decide +kernel
      | succ l ih =>
        have step := oneStep l 1
        rw [show hop 1 = 1 by decide +kernel] at step
        exact ih.trans step
    by_cases small : k+1 ≤ 6
    · rw [one_div,inv_mul_eq_div]
      exact le_trans ((div_le_one (by positivity : (0:ℝ) < rho^6)).2 (pow_le_pow_right₀ hr small))
        (by exact_mod_cast pos (k+1))
    obtain ⟨t, ht⟩ : ∃ t : ℕ, k+1=t+6 := ⟨k+1-6,by omega⟩
    rw [ht]
    have h1 := grow t 1
    have hw : w 1 = (10:ℝ)^38 := by unfold w; exact_mod_cast (show vec 1 = 10^38 by decide +kernel)
    rw [hw] at h1
    rw [pow_add,← mul_assoc,one_div,inv_mul_eq_div,div_mul_cancel₀ _ (pow_ne_zero 6 hr0.ne')]
    linarith
  obtain ⟨c,hc,hall⟩ := all_n_lower_of_chain hr (by positivity) chain
  have hq : 0 < q := by norm_num [q]
  have hpow : q ^ (24:ℕ) < rho := by norm_num [q,rho,numer]
  have hlt := Real.rpow_lt_rpow (pow_nonneg hq.le 24) hpow (by norm_num : (0:ℝ) < (24:ℝ)⁻¹)
  have eq : (q ^ (24 : ℕ)) ^ ((24 : ℝ)⁻¹) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    norm_num
  rw [eq] at hlt
  exact ⟨hlt.trans_le (le_sunflowerCapacity_of_exp_lower hc (hq.trans hlt) hall),
    eventually_pow_lt_maxSunflowerFree hc hq hlt hall⟩

#print axioms Walk49.capacity
end Walk49
