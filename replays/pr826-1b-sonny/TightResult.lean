/- Modified 2026-12-14 for an exact endpoint check using the original 16 certificates. -/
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
module
public import TightLeaves
public import TightRegime
@[expose] public section

namespace Erdos36

private theorem partition_lower_bound_nonneg {N : ℕ} (hN : 1 ≤ N)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) (hH0 : 0 ≤ -2 * muF N A) :
    (4017736094050463 : ℝ) / 10555311617942400 ≤ (MaxOverlap A B : ℝ) / (N : ℝ) := by
  set H : ℝ := -2 * muF N A
  by_cases h0 : H ≤ (3 : ℝ) / 8000
  · exact leaf_0_lower_bound hN hdisj hunion hcard (by simpa only [zero_div] using hH0) h0
  push Not at h0
  by_cases h1 : H ≤ (3 : ℝ) / 4000
  · exact leaf_1_lower_bound hN hdisj hunion hcard h0.le h1
  push Not at h1
  by_cases h2 : H ≤ (3 : ℝ) / 2000
  · exact leaf_2_lower_bound hN hdisj hunion hcard h1.le h2
  push Not at h2
  by_cases h3 : H ≤ (3 : ℝ) / 1000
  · exact leaf_3_lower_bound hN hdisj hunion hcard h2.le h3
  push Not at h3
  by_cases h4 : H ≤ (3 : ℝ) / 500
  · exact leaf_4_lower_bound hN hdisj hunion hcard h3.le h4
  push Not at h4
  by_cases h5 : H ≤ (1 : ℝ) / 100
  · exact leaf_5_lower_bound hN hdisj hunion hcard h4.le h5
  push Not at h5
  by_cases h6 : H ≤ (2 : ℝ) / 125
  · exact leaf_6_lower_bound hN hdisj hunion hcard h5.le h6
  push Not at h6
  by_cases h7 : H ≤ (13 : ℝ) / 500
  · exact leaf_7_lower_bound hN hdisj hunion hcard h6.le h7
  push Not at h7
  by_cases h8 : H ≤ (21 : ℝ) / 500
  · exact leaf_8_lower_bound hN hdisj hunion hcard h7.le h8
  push Not at h8
  by_cases h9 : H ≤ (13 : ℝ) / 200
  · exact leaf_9_lower_bound hN hdisj hunion hcard h8.le h9
  push Not at h9
  by_cases h10 : H ≤ (19 : ℝ) / 200
  · exact leaf_10_lower_bound hN hdisj hunion hcard h9.le h10
  push Not at h10
  by_cases h11 : H ≤ (7 : ℝ) / 50
  · exact leaf_11_lower_bound hN hdisj hunion hcard h10.le h11
  push Not at h11
  by_cases h12 : H ≤ (1 : ℝ) / 5
  · exact leaf_12_lower_bound hN hdisj hunion hcard h11.le h12
  push Not at h12
  by_cases h13 : H ≤ (7 : ℝ) / 25
  · exact leaf_13_lower_bound hN hdisj hunion hcard h12.le h13
  push Not at h13
  by_cases h14 : H ≤ (19 : ℝ) / 50
  · exact leaf_14_lower_bound hN hdisj hunion hcard h13.le h14
  push Not at h14
  by_cases h15 : H ≤ (1 : ℝ) / 2
  · exact leaf_15_lower_bound hN hdisj hunion hcard h14.le h15
  push Not at h15
  have hmu : (1 : ℝ) / 4 ≤ |muF N A| := by
    have : muF N A < -(1 : ℝ) / 4 := by linarith
    rw [abs_of_neg (by linarith)]; linarith
  exact tight_regime3_lower_bound hN hdisj hunion hcard hmu

private theorem partition_lower_bound {N : ℕ} (hN : 1 ≤ N)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) :
    (4017736094050463 : ℝ) / 10555311617942400 ≤ (MaxOverlap A B : ℝ) / (N : ℝ) := by
  rcases le_total 0 (-2 * muF N A) with hpos | hneg
  · exact partition_lower_bound_nonneg hN hdisj hunion hcard hpos
  · obtain ⟨hd', hu', hc'⟩ := reflect_partition hdisj hunion hcard
    have hmu' : muF N (reflectSet N A) = -muF N A :=
      muF_reflect hN hunion
    have hpos' : 0 ≤ -2 * muF N (reflectSet N A) := by linarith
    have hbd := partition_lower_bound_nonneg hN hd' hu' hc' hpos'
    rwa [maxOverlap_reflect] at hbd

end Erdos36

/-- **Finite-$N$ Minimum Overlap Lower Bound**: for every $N \ge 1$,
$M(N) / N \ge 4017736094050463 / 10555311617942400$. -/
theorem tight_finite (N : ℕ) (hN : 1 ≤ N) :
    (4017736094050463 : ℝ) / 10555311617942400 ≤ Erdos36.MinOverlapQuotient N := by
  unfold Erdos36.MinOverlapQuotient Erdos36.M
  set S : Set ℕ := {Erdos36.MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B) (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (_same_card : A.card = B.card)}
  have hne : S.Nonempty := by
    let A : Finset ℤ := Finset.Icc (1 : ℤ) N
    let B : Finset ℤ := Finset.Icc ((N : ℤ) + 1) (2 * N)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      simp only [A, B, Finset.mem_Icc] at hxA hxB; omega
    have hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N) := by
      ext x; simp only [A, B, Finset.mem_union, Finset.mem_Icc]; omega
    have hcard : A.card = B.card := by
      simp only [A, B, Int.card_Icc]; omega
    exact ⟨Erdos36.MaxOverlap A B, A, B, hdisj, hunion, hcard, rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  rcases hmem with ⟨A, B, hdisj, hunion, hcard, heq⟩
  rw [← heq]
  exact Erdos36.partition_lower_bound hN hdisj hunion hcard

namespace Erdos36

/-- **Asymptotic Minimum Overlap Lower Bound**:
$\liminf_{N \to \infty} M(N) / N \ge 4017736094050463 / 10555311617942400$. -/
theorem tight_liminf :
    (4017736094050463 : ℝ) / 10555311617942400 ≤ Filter.atTop.liminf Erdos36.MinOverlapQuotient := by
  refine Filter.le_liminf_of_le ?_ ?_
  · exact Filter.isCoboundedUnder_ge_of_le Filter.atTop (f := Erdos36.MinOverlapQuotient) (x := (1 : ℝ)) fun N => by
      by_cases hN : 1 ≤ N
      swap
      · have hN0 : N = 0 := by omega
        subst hN0; unfold MinOverlapQuotient; simp
      · unfold MinOverlapQuotient
        have hN_pos : (0 : ℝ) < N := by positivity
        -- `M N ≤ N` because any balanced partition has `MaxOverlap ≤ N`
        have hM_le : M N ≤ N := by
          unfold M
          let A : Finset ℤ := Finset.Icc (1 : ℤ) N
          let B : Finset ℤ := Finset.Icc ((N : ℤ) + 1) (2 * N)
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_left]; intro x hxA hxB
            simp only [A, B, Finset.mem_Icc] at hxA hxB; omega
          have hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N) := by
            ext x; simp only [A, B, Finset.mem_union, Finset.mem_Icc]; omega
          have hcard : A.card = B.card := by simp only [A, B, Int.card_Icc]; omega
          have hle_ex : sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
              (_ : Disjoint A B) (_ : A ∪ B = Finset.Icc (1 : ℤ) (2 * N)) (_ : A.card = B.card)} ≤ MaxOverlap A B :=
            Nat.sInf_le ⟨A, B, hdisj, hunion, hcard, rfl⟩
          have hmax_le : MaxOverlap A B ≤ N := by
            unfold MaxOverlap
            refine ciSup_le fun k => ?_
            unfold Overlap
            have hcardA : A.card = N := by simp only [A, Int.card_Icc]; omega
            calc ((A.product B).filter fun (a, b) => a - b = k).card
                ≤ (((A.product B).filter fun (a, b) => a - b = k).image Prod.fst).card := by
                  rw [Finset.card_image_of_injOn]
                  intro p hp q hq heq
                  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
                  ext
                  · exact heq
                  · omega
              _ ≤ A.card := Finset.card_le_card fun x hx => by
                  rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
                  exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
              _ = N := hcardA
          exact hle_ex.trans hmax_le
        exact (div_le_one hN_pos).mpr (by exact_mod_cast hM_le)
  · exact Filter.eventually_atTop.mpr ⟨1, fun N hN => tight_finite N hN⟩


theorem tight_decimal : (380636426424486794 : ℝ) / 1000000000000000000 < Filter.atTop.liminf MinOverlapQuotient :=
  lt_of_lt_of_le (by norm_num) tight_liminf

end Erdos36
#print axioms tight_finite
#print axioms Erdos36.tight_liminf
#print axioms Erdos36.tight_decimal
