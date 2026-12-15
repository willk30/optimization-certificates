/- Restated from Challenge.lean with fresh names. Modified 2026-12-14 to apply the proved theorems. -/
/-
Copyright 2026 J. P. Samar and The Erdos36LowerBound Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Solution


namespace Fresh36

/--
The number of solutions to the equation $a - b = k$, for $a \in A$ and $b \in B$.
This represents the "overlap" between sets $A$ and $B$ for a given difference $k$.
-/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ := ((A.product B).filter <| fun (a, b) => a - b = k).card

/--
The maximum overlap for a given pair of sets $A$ and $B$,
taken over all possible integer differences $k$.
-/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

/--
Let $A$ and $B$ be two complementary subsets, a splitting of the numbers $\{1, 2, \dots, 2n\}$,
such that both have the same cardinality $n$.
Define $M(n)$ to be the minimum `MaxOverlap` that can be achieved,
ranging over all such partitions $(A, B)$.
-/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/--
The quotient of the minimum maximum overlap $M(N)$ by $N$. The central question of the
minimum overlap problem is to determine the asymptotic behavior of this quotient as $N \to \infty$.
-/
noncomputable def MinOverlapQuotient (N : ℕ) := (M N : ℝ) / N

/-- The certified lower bound constant $3806364264 / 10000000000 = 0.3806364264$. -/
noncomputable def erdos_36.variants.lower.answer : ℝ := 3806364264 / 10000000000

end Fresh36

/-- **Finite-$N$ Minimum Overlap Lower Bound**: for every $N \ge 1$,
$M(N) / N \ge 3806364264 / 10000000000 = 0.3806364264$. -/
theorem fresh_finite (N : ℕ) (hN : 1 ≤ N) :
    (3806364264 : ℝ) / 10000000000 ≤ Fresh36.MinOverlapQuotient N := by
  exact minOverlap_lower_bound N hN

namespace Fresh36

/-- **Asymptotic Minimum Overlap Lower Bound**:
$\liminf_{N \to \infty} M(N) / N \ge 3806364264 / 10000000000 = 0.3806364264$. -/
theorem erdos_36_lower_liminf :
    (3806364264 : ℝ) / 10000000000 ≤ Filter.atTop.liminf Fresh36.MinOverlapQuotient := by
  exact Erdos36.erdos_36_lower_liminf

/-- Upstream `FormalConjectures/ErdosProblems/36.lean` lower-bound variant theorem:
witnesses $c = 3806364264 / 10000000000 > 0.379005$ with
$c \le \liminf_{N \to \infty} M(N) / N$. -/
theorem erdos_36.variants.lower :
    ∃ (c : ℝ), 0.379005 < c ∧ c ≤ Filter.atTop.liminf Fresh36.MinOverlapQuotient ∧
      c = Fresh36.erdos_36.variants.lower.answer := by
  exact Erdos36.erdos_36.variants.lower

/-- Explicit witness of strict improvement over `0.38063623` (`[Sam2026i]`). -/
theorem erdos_36_lower_exists :
    ∃ (c : ℝ), 0.38063623 < c ∧ c ≤ Filter.atTop.liminf Fresh36.MinOverlapQuotient := by
  exact Erdos36.erdos_36_lower_exists

end Fresh36

theorem integer_counts (N : ℕ) (hN : 1 ≤ N) :
    3806364264 * N ≤ 10000000000 * Fresh36.M N := by
  have h := fresh_finite N hN
  unfold Fresh36.MinOverlapQuotient at h
  have pos : (0:ℝ) < N := by positivity
  rw [div_le_div_iff₀ (by norm_num) pos] at h
  rw [mul_comm (Fresh36.M N : ℝ)] at h
  exact_mod_cast h
#print axioms minOverlap_lower_bound
#print axioms Erdos36.erdos_36_lower_liminf
#print axioms Erdos36.erdos_36.variants.lower
#print axioms Erdos36.erdos_36_lower_exists
#print axioms fresh_finite
#print axioms Fresh36.erdos_36_lower_liminf
#print axioms Fresh36.erdos_36.variants.lower
#print axioms Fresh36.erdos_36_lower_exists
#print axioms integer_counts
#print axioms Erdos36.periodic_variance_le_wirtinger
#print axioms Erdos36.binH_variance_le_five_twelfths
