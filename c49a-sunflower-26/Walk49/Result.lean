import Sound
import Check

namespace Walk49
open C49aSunflower

theorem stack_bound :
    (157059538467948451354 : ℝ) / 10^20 < sunflowerCapacity ∧
    ∀ᶠ n : ℕ in Filter.atTop, ((157059538467948451354 : ℝ) / 10^20) ^ n <
      (maxSunflowerFree n : ℝ) :=
  of_book Data.sizes Data.labels

#print axioms stack_bound
end Walk49
