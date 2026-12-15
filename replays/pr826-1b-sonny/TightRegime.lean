/- Modified 2026-12-14 for an exact endpoint check using the original 16 certificates. -/
/-
Copyright 2026 The Erdos36LowerBound Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module
public import Erdos36LowerBound.Regime3
@[expose] public section
namespace Erdos36
theorem tight_regime3_lower_bound {N : ℕ} (hN : 1 ≤ N) {A B : Finset ℤ}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) (hmu : (1 : ℝ) / 4 ≤ |muF N A|) :
    (4017736094050463 : ℝ) / 10555311617942400 ≤ (MaxOverlap A B : ℝ) / (N : ℝ) := by
  have hvar := moser_variance_ineq hN hdisj hunion hcard
  set M : ℝ := (MaxOverlap A B : ℝ) / (N : ℝ)
  have hM_nonneg : 0 ≤ M := by positivity
  have habs_sq : |muF N A| ^ 2 = (muF N A) ^ 2 := sq_abs _
  have hmu2 : (1 / 4 : ℝ) ^ 2 ≤ (muF N A) ^ 2 := by
    rw [← habs_sq]
    nlinarith [abs_nonneg (muF N A)]
  have hbound : 1 ≤ M ^ 2 * (8 - 24 * (1 / 4 : ℝ) ^ 2) := by nlinarith [sq_nonneg M]
  nlinarith

end Erdos36
