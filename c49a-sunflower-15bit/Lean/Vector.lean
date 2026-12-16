import Parameters
namespace Walk49
open C49aSunflower C49aSunflower.Asymptotics
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
def vec : State → ℕ := ![100000000000000000000000000000000000000, 97401822377511312756277113717253615350, 13169308965138587943661420391984455345, 23619201921960065130534732501541081048]
def numer : ℕ := 881524141771149290396630692141093
noncomputable def rho : ℝ := (numer : ℝ) / 10^30
noncomputable def w (i : State) : ℝ := (vec i : ℝ)
def hop : State → State := ![0, 1, 0, 0]

theorem goodVec : ∀ i : State, vec i ≤ 10^38 := by decide +kernel
theorem goodHop : ∀ i : State, 1 ≤ M i (hop i) := by decide +kernel
theorem atEnd : ∀ i : State, finish (hop (hop (hop (hop (hop (hop i)))))) = 1 := by decide +kernel

theorem mat : ∀ i, numer * vec i ≤ (∑ j, M i j * vec j) * 10^30 := by
  simp only [Fin.sum_univ_succ]
  decide +kernel

theorem subeigen (i : State) : rho * w i ≤ ∑ j, (M i j : ℝ) * w j := by
  unfold rho w
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<10^30)]
  exact_mod_cast mat i

end Walk49
