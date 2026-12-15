module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for the 3-sunflower-free capacity

The definitions agree with those in `Challenge`, which is not imported by the proof.
-/

@[expose] public section

namespace C49aSunflower

/-- Three subsets `A, B, C` of `Fin n` form a `3`-sunflower (Δ-system) if they are pairwise
distinct and all three pairwise intersections coincide. -/
def IsThreeSunflower {n : ℕ} (A B C : Finset (Fin n)) : Prop :=
  A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C

/-- A family `F` of subsets of `Fin n` is `3`-sunflower-free if it contains no `3`-sunflower. -/
def IsThreeSunflowerFree {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ¬ IsThreeSunflower A B C

/-- `maxSunflowerFree n` is the maximum cardinality `f(n)` of a `3`-sunflower-free family of
subsets of `Fin n`. -/
noncomputable def maxSunflowerFree (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ F : Finset (Finset (Fin n)), IsThreeSunflowerFree F ∧ F.card = k}

/-- The Erdős-Szemerédi `3`-sunflower-free capacity
`C_49 = μ_3^S = limsup_{n → ∞} f(n)^(1/n)`. -/
noncomputable def sunflowerCapacity : ℝ :=
  Filter.limsup (fun n : ℕ => (maxSunflowerFree n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- Exact Perron root `ρ(M)` of the `2 × 2` opposite-port transfer matrix
`M = [[26499, 16046], [36686, 26499]]`. -/
noncomputable def transferPerronRoot : ℝ :=
  ((26499 : ℝ) + 26499 +
    Real.sqrt (((26499 : ℝ) - 26499) ^ 2 +
      4 * (16046 : ℝ) * 36686)) / 2

/-- Certified rational lower bound `1570593862443117 / 10^15`. -/
noncomputable def recordBound : ℝ :=
  (1570593862443117 : ℝ) / (10 ^ 15 : ℝ)

end C49aSunflower
