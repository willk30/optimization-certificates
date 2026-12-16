import Check

namespace Walk49
open C49aSunflower

theorem stack_bound :
    (157162506806634606505 : ℝ) / 10^20 < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, ((157162506806634606505 : ℝ) / 10^20) ^ n <
      (maxSunflowerFree n : ℝ) :=
  capacity (by simp) Data.family Data.labels Data.sizes

#print axioms stack_bound
end Walk49
