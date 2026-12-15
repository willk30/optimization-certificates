import Result
/- Restate the numerical claim against fresh definitions, independent of the
   spelling of the goal in Growth.lean. This must pass by definitional equality. -/
namespace Audit49

def flower {n : ℕ} (a b c : Finset (Fin n)) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∩ b = a ∩ c ∧ a ∩ b = b ∩ c

def free {n : ℕ} (s : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ¬ flower a b c

noncomputable def largest (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ s : Finset (Finset (Fin n)), free s ∧ s.card = k}

theorem restated :
    (157059538467948451354 : ℝ) / 100000000000000000000 <
      Filter.limsup (fun n : ℕ => (largest n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop ∧
    ∀ᶠ n : ℕ in Filter.atTop, ((157059538467948451354 : ℝ) / 100000000000000000000) ^ n <
      (largest n : ℝ) := by
  have h := Walk49.stack_bound
  rw [show (10:ℝ)^20 = 100000000000000000000 by norm_num] at h
  exact h

#print axioms restated
end Audit49
