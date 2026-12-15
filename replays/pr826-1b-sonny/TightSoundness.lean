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

public import TightScalar
public import Erdos36LowerBound.KroneckerPSD
public import Erdos36LowerBound.EOProjection
public import Erdos36LowerBound.CutSoundness
public import Erdos36LowerBound.RandomOffsetBridge

/-!
# Soundness of Pure-$h$ Leaf Certificates (`PureHSoundness.lean`)

Connects the pure-kernel `Bool` certificate checkers in `CertKernel.lean`
(`verifyGroupMeta`, `checkRowBand8`, `checkAllOrbits`, `checkTightScalar`)
to the analytical finite-$N$ lower bound:
$$\frac{4017736094050463}{10555311617942400} \le \frac{M(N)}{N}$$
for every balanced partition $(A, B)$ whose linear moment $-2\mu_f(N, A)$ lies
in the leaf interval $[h_{\mathrm{lo}}, h_{\mathrm{hi}}]$.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos36

open CertKernel

/-! ### 1. `WordTree` Depth-Invariant & Exact Lookup Lemmas -/

/-- Well-formedness of a `WordTree` at depth `k`: `.zero` at any depth, `.leaf` only at depth `0`,
and `.node` only at depth `k + 1`. -/
inductive WFWordTree : ℕ → WordTree → Prop where
  | zero (k : ℕ) : WFWordTree k .zero
  | leaf (v : ℤ) : WFWordTree 0 (.leaf v)
  | node {k : ℕ} {l r : WordTree} : WFWordTree k l → WFWordTree k r → WFWordTree (k + 1) (.node l r)

lemma wf_addWordTree : ∀ (k idx : ℕ) (d : ℤ) {t : WordTree},
    WFWordTree k t → WFWordTree k (addWordTree k idx d t)
  | 0, _, d, .zero, _ => .leaf d
  | 0, _, d, .leaf v, _ => .leaf (v + d)
  | k + 1, idx, d, .zero, _ => by
    unfold addWordTree
    split_ifs
    · exact .node (wf_addWordTree k (idx / 2) d (.zero k)) (.zero k)
    · exact .node (.zero k) (wf_addWordTree k (idx / 2) d (.zero k))
  | k + 1, idx, d, .node l r, .node hl hr => by
    unfold addWordTree
    split_ifs
    · exact .node (wf_addWordTree k (idx / 2) d hl) hr
    · exact .node hl (wf_addWordTree k (idx / 2) d hr)

lemma wf_mergeWordTree : ∀ {k : ℕ} {t1 t2 : WordTree},
    WFWordTree k t1 → WFWordTree k t2 → WFWordTree k (mergeWordTree t1 t2)
  | _, _, _, .zero _, h2 => h2
  | _, _, _, .leaf v1, .zero _ => .leaf v1
  | _, _, _, .leaf v1, .leaf v2 => .leaf (v1 + v2)
  | _, _, _, .node hl1 hr1, .zero _ => .node hl1 hr1
  | _, _, _, .node hl1 hr1, .node hl2 hr2 =>
    .node (wf_mergeWordTree hl1 hl2) (wf_mergeWordTree hr1 hr2)

lemma getWordTree_zero (k idx : ℕ) : getWordTree k idx .zero = 0 := by cases k <;> rfl

lemma getWordTree_addWordTree : ∀ (k idx j : ℕ) (d : ℤ) {t : WordTree},
    WFWordTree k t → idx < 2 ^ k → j < 2 ^ k →
    getWordTree k j (addWordTree k idx d t) =
      getWordTree k j t + if j = idx then d else 0
  | 0, idx, j, d, .zero, _, hidx, hj => by
    have hi0 : idx = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [addWordTree, getWordTree]
  | 0, idx, j, d, .leaf v, _, hidx, hj => by
    have hi0 : idx = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [addWordTree, getWordTree]
  | k + 1, idx, j, d, .zero, _, hidx, hj => by
    have hidx' : idx / 2 < 2 ^ k := by rw [pow_succ] at hidx; omega
    have hj' : j / 2 < 2 ^ k := by rw [pow_succ] at hj; omega
    unfold addWordTree
    by_cases h1 : idx % 2 = 0 <;> by_cases h2 : j % 2 = 0
    · simp only [beq_iff_eq, h1, ↓reduceIte, getWordTree, h2]
      rw [getWordTree_addWordTree k (idx / 2) (j / 2) d (.zero k) hidx' hj', getWordTree_zero]
      have heq : (j / 2 = idx / 2) ↔ (j = idx) := by omega
      simp [heq]
    · simp only [beq_iff_eq, h1, ↓reduceIte, getWordTree, h2, getWordTree_zero]
      have hne : j ≠ idx := by omega
      simp [hne]
    · simp only [beq_iff_eq, h1, ↓reduceIte, getWordTree, h2, getWordTree_zero]
      have hne : j ≠ idx := by omega
      simp [hne]
    · simp only [beq_iff_eq, h1, ↓reduceIte, getWordTree, h2]
      rw [getWordTree_addWordTree k (idx / 2) (j / 2) d (.zero k) hidx' hj', getWordTree_zero]
      have heq : (j / 2 = idx / 2) ↔ (j = idx) := by omega
      simp [heq]
  | k + 1, idx, j, d, .node l r, .node hl hr, hidx, hj => by
    have hidx' : idx / 2 < 2 ^ k := by rw [pow_succ] at hidx; omega
    have hj' : j / 2 < 2 ^ k := by rw [pow_succ] at hj; omega
    unfold addWordTree
    by_cases h1 : idx % 2 = 0 <;> by_cases h2 : j % 2 = 0
    · simp only [beq_iff_eq, h1, ↓reduceIte, getWordTree, h2]
      rw [getWordTree_addWordTree k (idx / 2) (j / 2) d hl hidx' hj']
      have heq : (j / 2 = idx / 2) ↔ (j = idx) := by omega
      simp [heq]
    · simp only [beq_iff_eq, h1, ↓reduceIte, getWordTree, h2]
      have hne : j ≠ idx := by omega
      simp [hne]
    · simp only [beq_iff_eq, h1, ↓reduceIte, getWordTree, h2]
      have hne : j ≠ idx := by omega
      simp [hne]
    · simp only [beq_iff_eq, h1, ↓reduceIte, getWordTree, h2]
      rw [getWordTree_addWordTree k (idx / 2) (j / 2) d hr hidx' hj']
      have heq : (j / 2 = idx / 2) ↔ (j = idx) := by omega
      simp [heq]

lemma getWordTree_mergeWordTree : ∀ {k : ℕ} (j : ℕ) {t1 t2 : WordTree},
    WFWordTree k t1 → WFWordTree k t2 →
    getWordTree k j (mergeWordTree t1 t2) = getWordTree k j t1 + getWordTree k j t2
  | _, _, _, _, .zero _, _ => by simp [mergeWordTree, getWordTree_zero]
  | _, _, _, _, .leaf _, .zero _ => by simp [mergeWordTree, getWordTree_zero]
  | _, _, _, _, .leaf _, .leaf _ => by simp [mergeWordTree, getWordTree]
  | _, _, _, _, .node _ _, .zero _ => by simp [mergeWordTree, getWordTree_zero]
  | _, j, _, _, .node hl1 hr1, .node hl2 hr2 => by
    simp only [mergeWordTree, getWordTree]
    split_ifs
    · exact getWordTree_mergeWordTree (j / 2) hl1 hl2
    · exact getWordTree_mergeWordTree (j / 2) hr1 hr2

/-! ### 2. `treeSum16` & `treeSum32` Exact Sum Lemmas -/

lemma pairSumNat_sum : ∀ (xs : List ℕ), (pairSumNat xs).sum = xs.sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [pairSumNat, List.sum_cons, pairSumNat_sum rest]
    omega

lemma pairSumNat_length_le : ∀ (xs : List ℕ), (pairSumNat xs).length ≤ (xs.length + 1) / 2
  | [] => by simp [pairSumNat]
  | [_] => by simp [pairSumNat]
  | _ :: _ :: rest => by
    simp only [pairSumNat, List.length_cons]
    have ih := pairSumNat_length_le rest
    omega

lemma treeSum16_eq_sum {xs : List ℕ} (hlen : xs.length ≤ 16) :
    treeSum16 xs = xs.sum := by
  unfold treeSum16
  have h1 := pairSumNat_length_le xs
  have h2 := pairSumNat_length_le (pairSumNat xs)
  have h3 := pairSumNat_length_le (pairSumNat (pairSumNat xs))
  have h4 := pairSumNat_length_le (pairSumNat (pairSumNat (pairSumNat xs)))
  have hs := (pairSumNat_sum (pairSumNat (pairSumNat (pairSumNat xs)))).trans
    ((pairSumNat_sum (pairSumNat (pairSumNat xs))).trans
      ((pairSumNat_sum (pairSumNat xs)).trans (pairSumNat_sum xs)))
  match hm : pairSumNat (pairSumNat (pairSumNat (pairSumNat xs))) with
  | [] => rw [hm] at hs; simpa using hs
  | [a] => rw [hm] at hs; simpa using hs
  | _ :: _ :: _ => rw [hm] at h4; simp at h4; omega

lemma treeSum32_eq_sum {xs : List ℕ} (hlen : xs.length ≤ 32) :
    treeSum32 xs = xs.sum := by
  unfold treeSum32
  have h1 := pairSumNat_length_le xs
  have h2 := pairSumNat_length_le (pairSumNat xs)
  have h3 := pairSumNat_length_le (pairSumNat (pairSumNat xs))
  have h4 := pairSumNat_length_le (pairSumNat (pairSumNat (pairSumNat xs)))
  have h5 := pairSumNat_length_le (pairSumNat (pairSumNat (pairSumNat (pairSumNat xs))))
  have hs := (pairSumNat_sum (pairSumNat (pairSumNat (pairSumNat (pairSumNat xs))))).trans
    ((pairSumNat_sum (pairSumNat (pairSumNat (pairSumNat xs)))).trans
      ((pairSumNat_sum (pairSumNat (pairSumNat xs))).trans
        ((pairSumNat_sum (pairSumNat xs)).trans (pairSumNat_sum xs))))
  match hm : pairSumNat (pairSumNat (pairSumNat (pairSumNat (pairSumNat xs)))) with
  | [] => rw [hm] at hs; simpa using hs
  | [a] => rw [hm] at hs; simpa using hs
  | _ :: _ :: _ => rw [hm] at h5; simp at h5; omega

/-! ### 3. Soundness of `verifyRowFromSubs` and `verifyGroupMeta` -/

/-- Exact helper matching the `go` loop inside `CertKernel.verifyRowFromSubs`. -/
def verifyRowGo (pF pR uS : ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, [], fAcc, _, rAcc, sAcc => fAcc == pF && rAcc == pR && sAcc == uS
  | rem, sw :: sws, fAcc, fPow, rAcc, sAcc =>
    let len := if rem <= 16 then rem else 16
    let (ok, rSw, sSw) := revSubWord len sw 0 0
    if !ok then false
    else
      let rShift := if len == 16 then base16 else (baseSlot ^ len)
      verifyRowGo pF pR uS (rem - len) sws (fAcc + sw * fPow) (fPow * base16) (rAcc * rShift + rSw) (sAcc + sSw)

lemma verifyRowFromSubs_eq_go (dim : ℕ) (subs : List ℕ) (pF pR uS : ℕ) :
    verifyRowFromSubs dim subs pF pR uS = verifyRowGo pF pR uS dim subs 0 1 0 0 := by
  unfold verifyRowFromSubs
  suffices ∀ rem s fA fP rA sA,
      verifyRowFromSubs.go pF pR uS rem s fA fP rA sA = verifyRowGo pF pR uS rem s fA fP rA sA from
    this dim subs 0 1 0 0
  intro rem s
  induction s generalizing rem with
  | nil => intros; rfl
  | cons sw sws ih =>
    intro fA fP rA sA
    unfold verifyRowFromSubs.go verifyRowGo
    dsimp only []
    by_cases h1 : (revSubWord (if rem ≤ 16 then rem else 16) sw 0 0).1 = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ _ _ _
    · have hf : (revSubWord (if rem ≤ 16 then rem else 16) sw 0 0).1 = false := Bool.eq_false_iff.mpr h1
      simp [hf]

lemma verifyRowGo_sound (pF pR uS : ℕ) :
    ∀ (subs : List ℕ) (rem fAcc fPow rAcc sAcc offset : ℕ),
      rem ≤ 16 * subs.length →
      fPow = baseSlot ^ offset →
      verifyRowGo pF pR uS rem subs fAcc fPow rAcc sAcc = true →
      ∃ (u : Fin rem → ℕ),
        (∀ p, u p < limbCap) ∧
        pF = fAcc + (∑ p : Fin rem, u p * baseSlot ^ p.val) * baseSlot ^ offset ∧
        pR = rAcc * baseSlot ^ rem + ∑ p : Fin rem, u p * baseSlot ^ (rem - 1 - p.val) ∧
        uS = sAcc + ∑ p : Fin rem, u p
  | [], rem, fAcc, fPow, rAcc, sAcc, offset, hrem, _, h => by
    have hr0 : rem = 0 := by simp at hrem; omega
    subst hr0
    simp only [verifyRowGo, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨Fin.elim0, fun p => Fin.elim0 p, by simp [h.1.1], by simp [h.1.2], by simp [h.2]⟩
  | sw :: sws, rem, fAcc, fPow, rAcc, sAcc, offset, hrem, hfpow, h => by
    unfold verifyRowGo at h
    dsimp only [] at h
    set len := if rem ≤ 16 then rem else 16
    have hlen_le : len ≤ rem := by dsimp [len]; split_ifs <;> omega
    have hrem' : rem - len ≤ 16 * sws.length := by
      simp only [List.length_cons] at hrem
      dsimp [len] at *; split_ifs <;> omega
    cases hok : (revSubWord len sw 0 0).1
    · simp only [hok, Bool.not_false, ↓reduceIte] at h; simp at h
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hrshift : (if (len == 16) = true then base16 else baseSlot ^ len) = baseSlot ^ len := by
        by_cases h16 : len = 16
        · simp [h16, base16]
        · simp [h16]
      rw [hrshift] at h
      have hfpow' : fPow * base16 = baseSlot ^ (offset + 16) := by
        rw [hfpow, base16, pow_add]
      obtain ⟨u1, hu1, hsw, hr1, hs1⟩ := revSubWord_sound len sw 0 0 hok
      simp only [zero_mul, zero_add] at hr1 hs1
      obtain ⟨u2, hu2, hf2, hr2, hs2⟩ :=
        verifyRowGo_sound pF pR uS sws (rem - len)
          (fAcc + sw * fPow) (fPow * base16)
          (rAcc * baseSlot ^ len + (revSubWord len sw 0 0).2.1)
          (sAcc + (revSubWord len sw 0 0).2.2)
          (offset + 16) hrem' hfpow' h
      -- Combine u1 : Fin len → ℕ and u2 : Fin (rem - len) → ℕ into u : Fin rem → ℕ
      let u : Fin rem → ℕ := fun p =>
        if hp : p.val < len then u1 ⟨p.val, hp⟩
        else u2 ⟨p.val - len, by omega⟩
      have hu_lt : ∀ p : Fin rem, u p < limbCap := fun p => by
        dsimp [u]; split_ifs with hp
        · exact hu1 ⟨p.val, hp⟩
        · exact hu2 ⟨p.val - len, by omega⟩
      have hsplit_sum : ∀ (g : ℕ → ℕ → ℕ),
          ∑ p : Fin rem, g p.val (u p) =
          (∑ q : Fin len, g q.val (u1 q)) +
          ∑ r : Fin (rem - len), g (len + r.val) (u2 r) := by
        intro g
        have heq1 : ∑ p : Fin rem, g p.val (u p) =
            ∑ i ∈ Finset.range rem, if hi : i < rem then g i (u ⟨i, hi⟩) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < rem then g i (u ⟨i, hi⟩) else 0)]
          refine Finset.sum_congr rfl fun p _ => by simp [p.isLt]
        have hrem_eq : rem = len + (rem - len) := by omega
        rw [heq1]
        conv_lhs => arg 1; rw [hrem_eq]
        rw [Finset.sum_range_add]
        congr 1
        · rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : i < rem then g i (u ⟨i, hi⟩) else 0)]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hp' : p.val < rem := by omega
          simp [p.isLt, hp', u]
        · rw [← Fin.sum_univ_eq_sum_range (fun i => if hi : len + i < rem then g (len + i) (u ⟨len + i, hi⟩) else 0)]
          refine Finset.sum_congr rfl fun p _ => ?_
          have hp' : len + p.val < rem := by omega
          have hnot : ¬(len + p.val < len) := by omega
          simp only [hp', ↓reduceDIte, u, hnot, Nat.add_sub_cancel_left]
      refine ⟨u, hu_lt, ?_, ?_, ?_⟩
      · -- pF
        rw [hf2, hsplit_sum (fun i x => x * baseSlot ^ i), hsw, hfpow]
        by_cases h16 : rem ≤ 16
        · have hlen_eq : len = rem := by dsimp [len]; simp [h16]
          have hzero : rem - len = 0 := by omega
          have hsum2 : ∑ r : Fin (rem - len), u2 r * baseSlot ^ (len + r.val) = 0 :=
            Finset.sum_eq_zero fun r _ => absurd r.isLt (by omega)
          have hsum2' : ∑ r : Fin (rem - len), u2 r * baseSlot ^ r.val = 0 :=
            Finset.sum_eq_zero fun r _ => absurd r.isLt (by omega)
          rw [hsum2, hsum2']; ring
        · have hlen_eq : len = 16 := by dsimp [len]; simp [h16]
          have hpow_shift : ∑ r : Fin (rem - len), u2 r * baseSlot ^ (len + r.val) =
              (∑ r : Fin (rem - len), u2 r * baseSlot ^ r.val) * baseSlot ^ 16 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by
              rw [show len + r.val = r.val + 16 by omega, pow_add]; ring
          rw [hpow_shift, pow_add]; ring
      · -- pR
        rw [hr2, hr1, hsplit_sum (fun i x => x * baseSlot ^ (rem - 1 - i))]
        have h1 : ∑ q : Fin len, u1 q * baseSlot ^ (rem - 1 - q.val) =
            (∑ q : Fin len, u1 q * baseSlot ^ (len - 1 - q.val)) * baseSlot ^ (rem - len) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hexp : rem - 1 - q.val = (len - 1 - q.val) + (rem - len) := by omega
          rw [hexp, pow_add]; ring
        have h2 : ∑ r : Fin (rem - len), u2 r * baseSlot ^ (rem - 1 - (len + r.val)) =
            ∑ r : Fin (rem - len), u2 r * baseSlot ^ (rem - len - 1 - r.val) :=
          Finset.sum_congr rfl fun r _ => by
            have hexp : rem - 1 - (len + r.val) = rem - len - 1 - r.val := by omega
            rw [hexp]
        have hpow_rem : baseSlot ^ rem = baseSlot ^ len * baseSlot ^ (rem - len) := by
          rw [← pow_add, Nat.add_sub_of_le hlen_le]
        rw [h1, h2, hpow_rem]; ring
      · -- uS
        rw [hs2, hs1, hsplit_sum (fun _ x => x)]; ring

lemma verifyRowFromSubs_sound {dim pF pR uS : ℕ} {subs : List ℕ}
    (hlen : dim ≤ 16 * subs.length)
    (hok : verifyRowFromSubs dim subs pF pR uS = true) :
    ∃ (u : Fin dim → ℕ),
      (∀ p, u p < limbCap) ∧
      pF = ∑ p : Fin dim, u p * baseSlot ^ p.val ∧
      pR = ∑ p : Fin dim, u p * baseSlot ^ (dim - 1 - p.val) ∧
      uS = ∑ p : Fin dim, u p := by
  rw [verifyRowFromSubs_eq_go] at hok
  obtain ⟨u, hu, hf, hr, hs⟩ := verifyRowGo_sound pF pR uS subs dim 0 1 0 0 0 hlen rfl hok
  simp only [zero_add, pow_zero, mul_one, zero_mul] at hf hr hs
  exact ⟨u, hu, hf, hr, hs⟩

/-! ### 4. `gershBlock16OnTheFly` & `gershRowAllBlocksOnTheFly` Soundness -/

lemma gershBlock16_sound (isEven : Bool) (sp : LeafSpec) (cutTree : WordTree)
    (S_nat dKB2 shiftMid rLo i jBase pFi uSi : ℕ)
    (Mrow : ℕ → ℤ) (dotUfn : ℕ → ℕ) (uSfn : ℕ → ℕ)
    (hM : ∀ j, Mrow j = (if isEven then baseEvenEntry sp i j else baseOddEntry sp i j) +
        getWordTree 11 ((i - rLo) * 256 + j) cutTree) :
    ∀ (k : ℕ) (pRs uSs offs : List ℕ) (hlen : pRs.length = uSs.length),
      (∀ m (hm : m < pRs.length),
        dotUfn (jBase + k + m) = ((pFi * pRs[m]) / shiftMid) % baseSlot ∧
        uSfn (jBase + k + m) = uSs[m]'(by omega)) →
      (gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi k pRs uSs offs).1 = true →
      (∀ m < pRs.length,
        let j := jBase + k + m
        let eij : ℤ := Int.ofNat Q2_nat * Mrow j + Int.ofNat (S_nat * KB_nat * (uSi + uSfn j)) -
          Int.ofNat (S_nat * (dotUfn j + dKB2))
        j = i → 0 < eij ∧ (gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi k pRs uSs offs).2.1 = eij.natAbs) ∧
      (gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi k pRs uSs offs).2.2.sum = offs.sum +
        ∑ m ∈ Finset.range pRs.length,
          let j := jBase + k + m
          if j = i then 0
          else (Int.ofNat Q2_nat * Mrow j + Int.ofNat (S_nat * KB_nat * (uSi + uSfn j)) -
            Int.ofNat (S_nat * (dotUfn j + dKB2))).natAbs := by
  intro k pRs
  induction pRs generalizing k with
  | nil =>
    intro uSs offs hlen _ hok
    cases uSs with
    | nil => exact ⟨fun _ hm => by simp at hm, by simp [gershBlock16OnTheFly]⟩
    | cons _ _ => simp at hlen
  | cons pRj pRs ih =>
    intro uSs offs hlen hmatch hok
    cases uSs with
    | nil => simp at hlen
    | cons uSj uSs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h0 := hmatch 0 (Nat.zero_lt_succ _)
      simp only [add_zero, List.getElem_cons_zero] at h0
      have hrest : ∀ m (hm : m < pRs.length),
          dotUfn (jBase + (k + 1) + m) = ((pFi * pRs[m]) / shiftMid) % baseSlot ∧
          uSfn (jBase + (k + 1) + m) = uSs[m]'(by omega) := by
        intro m hm
        have hm' := hmatch (m + 1) (Nat.succ_lt_succ hm)
        have heq : jBase + k + (m + 1) = jBase + (k + 1) + m := by omega
        rw [heq] at hm'
        simpa using hm'
      unfold gershBlock16OnTheFly at hok ⊢
      dsimp only [] at hok ⊢
      rw [← hM (jBase + k), ← h0.1, ← h0.2] at hok ⊢
      set e0 : ℤ := Int.ofNat Q2_nat * Mrow (jBase + k) +
        Int.ofNat (S_nat * KB_nat * (uSi + uSfn (jBase + k))) -
        Int.ofNat (S_nat * (dotUfn (jBase + k) + dKB2))
      by_cases hji : jBase + k = i
      · have hbeq : (jBase + k == i) = true := beq_iff_eq.mpr hji
        simp only [hbeq, ↓reduceIte] at hok ⊢
        by_cases hpos : (0 < e0)
        · simp only [decide_eq_true hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          have ⟨hdiag, hsum⟩ := ih (k + 1) uSs offs hlen hrest hok
          refine ⟨fun m hm hj => ?_, ?_⟩
          · cases m with
            | zero => exact ⟨by simpa [e0] using hpos, by simp [e0]⟩
            | succ m' =>
              have hne : jBase + k + (m' + 1) ≠ i := by omega
              exact absurd hj hne
          · rw [hsum]
            simp only [List.length_cons, Finset.sum_range_succ', add_zero, hji, ↓reduceIte]
            have hcongr : ∑ x ∈ Finset.range pRs.length,
                (if jBase + (k + 1) + x = i then 0
                 else (Int.ofNat Q2_nat * Mrow (jBase + (k + 1) + x) +
                   Int.ofNat (S_nat * KB_nat * (uSi + uSfn (jBase + (k + 1) + x))) -
                   Int.ofNat (S_nat * (dotUfn (jBase + (k + 1) + x) + dKB2))).natAbs) =
                ∑ x ∈ Finset.range pRs.length,
                (if jBase + k + (x + 1) = i then 0
                 else (Int.ofNat Q2_nat * Mrow (jBase + k + (x + 1)) +
                   Int.ofNat (S_nat * KB_nat * (uSi + uSfn (jBase + k + (x + 1)))) -
                   Int.ofNat (S_nat * (dotUfn (jBase + k + (x + 1)) + dKB2))).natAbs) :=
              Finset.sum_congr rfl fun m _ => by
                have heq : jBase + (k + 1) + m = jBase + k + (m + 1) := by omega
                rw [heq]
            rw [hcongr, hji]
        · simp only [decide_eq_false hpos, Bool.not_false, ↓reduceIte] at hok
          simp at hok
      · have hbeq : (jBase + k == i) = false := beq_eq_false_iff_ne.mpr hji
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have ⟨hdiag, hsum⟩ := ih (k + 1) uSs (e0.natAbs :: offs) hlen hrest hok
        refine ⟨fun m hm hj => ?_, ?_⟩
        · cases m with
          | zero => simp at hj; exact absurd hj hji
          | succ m' =>
            have heq : jBase + k + (m' + 1) = jBase + (k + 1) + m' := by omega
            rw [heq] at hj
            simpa [heq] using hdiag m' (by simp only [List.length_cons] at hm; omega) hj
        · simp only [List.length_cons, Finset.sum_range_succ', add_zero, hji, ↓reduceIte, hsum, List.sum_cons]
          have hcongr : ∑ m ∈ Finset.range pRs.length,
              (if jBase + (k + 1) + m = i then 0
               else (Int.ofNat Q2_nat * Mrow (jBase + (k + 1) + m) +
                 Int.ofNat (S_nat * KB_nat * (uSi + uSfn (jBase + (k + 1) + m))) -
                 Int.ofNat (S_nat * (dotUfn (jBase + (k + 1) + m) + dKB2))).natAbs) =
              ∑ m ∈ Finset.range pRs.length,
              (if jBase + k + (m + 1) = i then 0
               else (Int.ofNat Q2_nat * Mrow (jBase + k + (m + 1)) +
                 Int.ofNat (S_nat * KB_nat * (uSi + uSfn (jBase + k + (m + 1)))) -
                 Int.ofNat (S_nat * (dotUfn (jBase + k + (m + 1)) + dKB2))).natAbs) :=
            Finset.sum_congr rfl fun m _ => by
              have heq : jBase + (k + 1) + m = jBase + k + (m + 1) := by omega
              rw [heq]
          rw [hcongr]; omega

lemma gershRowAllBlocks_sound (isEven : Bool) (sp : LeafSpec) (cutTree : WordTree)
    (S_nat dKB2 shiftMid rLo i pFi uSi : ℕ)
    (Mrow : ℕ → ℤ) (dotUfn : ℕ → ℕ) (uSfn : ℕ → ℕ)
    (hM : ∀ j, Mrow j = (if isEven then baseEvenEntry sp i j else baseOddEntry sp i j) +
        getWordTree 11 ((i - rLo) * 256 + j) cutTree) :
    ∀ (rGs uGs : List (List ℕ)) (jBase diagVal : ℕ) (blockSums : List ℕ)
      (hG_len : rGs.length = uGs.length)
      (_hG_le : rGs.length + blockSums.length ≤ 16)
      (hG_blk : ∀ g (hg : g < rGs.length), rGs[g].length = (uGs[g]'(by omega)).length ∧
        rGs[g].length ≤ 16 ∧ (g + 1 < rGs.length → rGs[g].length = 16)),
      (∀ g (hg : g < rGs.length) m (hm : m < rGs[g].length),
        dotUfn (jBase + 16 * g + m) = ((pFi * rGs[g][m]) / shiftMid) % baseSlot ∧
        uSfn (jBase + 16 * g + m) = (uGs[g]'(by omega))[m]'(by have := (hG_blk g hg).1; omega)) →
      (i < jBase → diagVal = (Int.ofNat Q2_nat * Mrow i + Int.ofNat (S_nat * KB_nat * (uSi + uSfn i)) -
        Int.ofNat (S_nat * (dotUfn i + dKB2))).natAbs ∧
        0 < Int.ofNat Q2_nat * Mrow i + Int.ofNat (S_nat * KB_nat * (uSi + uSfn i)) -
          Int.ofNat (S_nat * (dotUfn i + dKB2))) →
      (jBase ≤ i → i < jBase + rGs.flatten.length) →
      gershRowAllBlocksOnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i pFi uSi
        jBase rGs uGs diagVal blockSums = true →
      0 < Int.ofNat Q2_nat * Mrow i + Int.ofNat (S_nat * KB_nat * (uSi + uSfn i)) -
        Int.ofNat (S_nat * (dotUfn i + dKB2)) ∧
      blockSums.sum +
        ∑ m ∈ Finset.range rGs.flatten.length,
          (if jBase + m = i then 0
           else (Int.ofNat Q2_nat * Mrow (jBase + m) + Int.ofNat (S_nat * KB_nat * (uSi + uSfn (jBase + m))) -
             Int.ofNat (S_nat * (dotUfn (jBase + m) + dKB2))).natAbs) <
        (Int.ofNat Q2_nat * Mrow i + Int.ofNat (S_nat * KB_nat * (uSi + uSfn i)) -
          Int.ofNat (S_nat * (dotUfn i + dKB2))).natAbs := by
  intro rGs
  induction rGs with
  | nil =>
    intro uGs jBase diagVal blockSums hlen hblen _ _ hdiag_prev hi_in hok
    cases uGs with
    | nil =>
      simp only [List.flatten_nil, List.length_nil, add_zero] at hi_in ⊢
      have hilt : i < jBase := by
        by_contra hge; push Not at hge; have := hi_in hge; omega
      obtain ⟨hdeq, hdpos⟩ := hdiag_prev hilt
      unfold gershRowAllBlocksOnTheFly at hok
      simp only [decide_eq_true_eq] at hok
      rw [treeSum16_eq_sum (by simpa using hblen)] at hok
      exact ⟨hdpos, by simpa [hdeq] using hok⟩
    | cons _ _ => simp at hlen
  | cons rGrp rGs ih =>
    intro uGs jBase diagVal blockSums hlen hblen hgrp hmatch hdiag_prev hi_in hok
    cases uGs with
    | nil => simp at hlen
    | cons uGrp uGs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h0len := hgrp 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0len
      have h0match : ∀ m (hm : m < rGrp.length),
          dotUfn (jBase + 0 + m) = ((pFi * rGrp[m]) / shiftMid) % baseSlot ∧
          uSfn (jBase + 0 + m) = uGrp[m]'(by omega) := fun m hm => by
        simpa using hmatch 0 (Nat.zero_lt_succ _) m hm
      unfold gershRowAllBlocksOnTheFly at hok
      dsimp only [] at hok
      set res := gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi 0 rGrp uGrp []
      cases hres1 : res.1
      · simp only [hres1, Bool.not_false, ↓reduceIte] at hok; simp at hok
      · simp only [hres1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have ⟨hdiag0, hsum0⟩ := gershBlock16_sound isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi
          Mrow dotUfn uSfn hM 0 rGrp uGrp [] h0len.1 h0match hres1
        simp only [List.sum_nil, zero_add, add_zero] at hsum0
        have hoffs_len : res.2.2.length ≤ 16 := by
          -- Each element of rGrp contributes at most 1 entry to offs (length ≤ rGrp.length ≤ 16)
          have hlen_le : ∀ k (ps us os : List ℕ),
              (gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi k ps us os).2.2.length ≤
                ps.length + os.length := by
            intro k ps; induction ps generalizing k with
            | nil => intro us os; cases us <;> simp [gershBlock16OnTheFly]
            | cons p ps ihp =>
              intro us os; cases us with
              | nil => simp [gershBlock16OnTheFly]
              | cons u us =>
                unfold gershBlock16OnTheFly; dsimp only []
                by_cases hji : (jBase + k == i) = true
                · simp only [hji, ↓reduceIte]
                  split_ifs
                  · simp only [List.length_nil]; omega
                  · have h1 := ihp (k + 1) us os
                    change (gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi (k + 1) ps us os).2.2.length ≤ (p :: ps).length + os.length
                    simp only [List.length_cons]; omega
                  · simp only [List.length_nil]; omega
                  · have h1 := ihp (k + 1) us os
                    change (gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi (k + 1) ps us os).2.2.length ≤ (p :: ps).length + os.length
                    simp only [List.length_cons]; omega
                · simp only [hji, Bool.false_eq_true, ↓reduceIte]
                  exact (ihp (k + 1) us _).trans (by simp only [List.length_cons]; omega)
          have h1 := hlen_le 0 rGrp uGrp []
          have h2 : rGrp.length ≤ 16 := h0len.2.1
          simp only [List.length_nil, add_zero] at h1
          exact h1.trans h2
        have htree0 : treeSum16 res.2.2 = ∑ m ∈ Finset.range rGrp.length,
            (if jBase + m = i then 0
             else (Int.ofNat Q2_nat * Mrow (jBase + m) + Int.ofNat (S_nat * KB_nat * (uSi + uSfn (jBase + m))) -
               Int.ofNat (S_nat * (dotUfn (jBase + m) + dKB2))).natAbs) := by
          rw [treeSum16_eq_sum hoffs_len, hsum0]
        -- Apply IH to (rGs, uGs)
        have hgrp' : ∀ g (hg : g < rGs.length), rGs[g].length = (uGs[g]'(by omega)).length ∧
            rGs[g].length ≤ 16 ∧ (g + 1 < rGs.length → rGs[g].length = 16) := fun g hg => by
          simpa using hgrp (g + 1) (Nat.succ_lt_succ hg)
        have hmatch' : ∀ g (hg : g < rGs.length) m (hm : m < rGs[g].length),
            dotUfn (jBase + 16 + 16 * g + m) = ((pFi * rGs[g][m]) / shiftMid) % baseSlot ∧
            uSfn (jBase + 16 + 16 * g + m) = (uGs[g]'(by omega))[m]'(by have := (hgrp' g hg).1; omega) := by
          intro g hg m hm
          have hm' := hmatch (g + 1) (Nat.succ_lt_succ hg) m hm
          have heq : jBase + 16 * (g + 1) + m = jBase + 16 + 16 * g + m := by omega
          rw [heq] at hm'
          simpa using hm'
        have hdiag_next : i < jBase + 16 →
            (if res.2.1 == 0 then diagVal else res.2.1) =
              (Int.ofNat Q2_nat * Mrow i + Int.ofNat (S_nat * KB_nat * (uSi + uSfn i)) -
                Int.ofNat (S_nat * (dotUfn i + dKB2))).natAbs ∧
            0 < Int.ofNat Q2_nat * Mrow i + Int.ofNat (S_nat * KB_nat * (uSi + uSfn i)) -
              Int.ofNat (S_nat * (dotUfn i + dKB2)) := by
          intro hilt
          by_cases hlt0 : i < jBase
          · -- Diagonal was in an earlier block; res.2.1 = 0 because jBase + k ≥ jBase > i
            have hres0 : ∀ k (ps us os : List ℕ), (∀ m, jBase + k + m ≠ i) →
                (gershBlock16OnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i jBase pFi uSi k ps us os).2.1 = 0 := by
              intro k ps; induction ps generalizing k with
              | nil => intro us os _; cases us <;> rfl
              | cons p ps ihp =>
                intro us os hne; cases us with
                | nil => rfl
                | cons u us =>
                  unfold gershBlock16OnTheFly; dsimp only []
                  have hne0 : jBase + k ≠ i := by simpa using hne 0
                  simp only [beq_iff_eq, hne0, ↓reduceIte]
                  exact ihp (k + 1) us _ fun m => by
                    have := hne (m + 1); have heq : jBase + (k + 1) + m = jBase + k + (m + 1) := by omega
                    rw [heq]; exact this
            have hz : res.2.1 = 0 := hres0 0 rGrp uGrp [] fun m => by omega
            simp only [hz, beq_self_eq_true, ↓reduceIte]
            exact hdiag_prev hlt0
          · push Not at hlt0
            have hm_lt : i - jBase < rGrp.length := by
              by_cases hnil : rGs = []
              · subst hnil
                have := hi_in hlt0
                simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at this
                omega
              · have h16 : rGrp.length = 16 := h0len.2.2 (by
                  cases rGs with
                  | nil => exact absurd rfl hnil
                  | cons _ _ => simp)
                omega
            have ⟨hpos, hdeq⟩ := hdiag0 (i - jBase) hm_lt (by omega)
            have hj_eq : jBase + 0 + (i - jBase) = i := by omega
            rw [hj_eq] at hpos hdeq
            have hne0 : res.2.1 ≠ 0 := by rw [hdeq]; omega
            simp only [beq_iff_eq, hne0, ↓reduceIte]
            exact ⟨hdeq, hpos⟩
        have hi_in' : jBase + 16 ≤ i → i < jBase + 16 + rGs.flatten.length := by
          intro hge
          have hlt := hi_in (by omega)
          simp only [List.flatten_cons, List.length_append] at hlt
          omega
        have ⟨hpos_i, hsum_lt⟩ := ih uGs (jBase + 16) (if res.2.1 == 0 then diagVal else res.2.1)
          (treeSum16 res.2.2 :: blockSums) hlen (by simp only [List.length_cons] at hblen ⊢; omega)
          hgrp' hmatch' hdiag_next hi_in' hok
        refine ⟨hpos_i, ?_⟩
        simp only [List.sum_cons, htree0, List.flatten_cons, List.length_append] at hsum_lt ⊢
        rw [Finset.sum_range_add]
        by_cases hnil : rGs = []
        · subst hnil; simp only [List.flatten_nil, List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero] at hsum_lt ⊢
          omega
        · have h16 : rGrp.length = 16 := h0len.2.2 (by
            cases rGs with
            | nil => exact absurd rfl hnil
            | cons _ _ => simp)
          rw [h16] at hsum_lt ⊢
          have hcongr : ∑ x ∈ Finset.range rGs.flatten.length,
              (if jBase + (16 + x) = i then 0
               else (Int.ofNat Q2_nat * Mrow (jBase + (16 + x)) +
                 Int.ofNat (S_nat * KB_nat * (uSi + uSfn (jBase + (16 + x)))) -
                 Int.ofNat (S_nat * (dotUfn (jBase + (16 + x)) + dKB2))).natAbs) =
              ∑ x ∈ Finset.range rGs.flatten.length,
              (if jBase + 16 + x = i then 0
               else (Int.ofNat Q2_nat * Mrow (jBase + 16 + x) +
                 Int.ofNat (S_nat * KB_nat * (uSi + uSfn (jBase + 16 + x))) -
                 Int.ofNat (S_nat * (dotUfn (jBase + 16 + x) + dKB2))).natAbs) :=
            Finset.sum_congr rfl fun x _ => by rw [add_assoc]
          rw [hcongr]; omega

/-! ### 5. Master Block PSD Theorem (`blockCert_psd`) -/

/-- **Kronecker Cholesky–Gershgorin Block PSD Theorem**:
if every row `i : Fin dim` (`1 ≤ dim ≤ 256`) passes `verifyRowFromSubs` and
`gershRowAllBlocksOnTheFly` against a symmetric integer matrix `M_int`, then `M_int` is PSD. -/
theorem blockCert_psd {dim : ℕ} (hdim1 : 1 ≤ dim) (hdim256 : dim ≤ 256)
    (isEven : Bool) (sp : LeafSpec)
    (S_nat dKB2 shiftMid : ℕ) (hS_pos : 0 < S_nat)
    (hdKB2 : dKB2 = dim * KB_nat ^ 2) (hshift : shiftMid = baseSlot ^ (dim - 1))
    (bRevGroups uSumGroups : List (List ℕ))
    (hG_len : bRevGroups.length = uSumGroups.length)
    (hG_le16 : bRevGroups.length ≤ 16)
    (hG_flat : bRevGroups.flatten.length = dim)
    (hG_blk : ∀ g (hg : g < bRevGroups.length),
      bRevGroups[g].length = (uSumGroups[g]'(by omega)).length ∧
      bRevGroups[g].length ≤ 16 ∧ (g + 1 < bRevGroups.length → bRevGroups[g].length = 16))
    (pF pR uS : Fin dim → ℕ)
    (hG_match : ∀ g (hg : g < bRevGroups.length) m (hm : m < bRevGroups[g].length),
      ∃ (hj : 16 * g + m < dim),
        bRevGroups[g][m] = pR ⟨16 * g + m, hj⟩ ∧
        (uSumGroups[g]'(by omega))[m]'(by have := (hG_blk g hg).1; omega) = uS ⟨16 * g + m, hj⟩)
    (bSubs : Fin dim → List ℕ)
    (hSubs_len : ∀ i : Fin dim, dim ≤ 16 * (bSubs i).length)
    (hMeta : ∀ i : Fin dim, verifyRowFromSubs dim (bSubs i) (pF i) (pR i) (uS i) = true)
    (M_int : Fin dim → Fin dim → ℤ)
    (hM_sym : ∀ i j, M_int i j = M_int j i)
    (hRows : ∀ i : Fin dim, ∃ (rLo : ℕ) (cutTree : WordTree),
      (∀ j : Fin dim, M_int i j =
        (if isEven then baseEvenEntry sp i.val j.val else baseOddEntry sp i.val j.val) +
        getWordTree 11 ((i.val - rLo) * 256 + j.val) cutTree) ∧
      gershRowAllBlocksOnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo i.val (pF i) (uS i)
        0 bRevGroups uSumGroups 0 [] = true) :
    ∀ y : Fin dim → ℝ, 0 ≤ ∑ i : Fin dim, ∑ j : Fin dim, (M_int i j : ℝ) * y i * y j := by
  -- 1. Extract Kronecker limb vectors `u : Fin dim → Fin dim → ℕ` from `hMeta`
  have hu_ex : ∀ i : Fin dim, ∃ u : Fin dim → ℕ,
      (∀ p, u p < limbCap) ∧
      pF i = ∑ p : Fin dim, u p * baseSlot ^ p.val ∧
      pR i = ∑ p : Fin dim, u p * baseSlot ^ (dim - 1 - p.val) ∧
      uS i = ∑ p : Fin dim, u p := fun i => verifyRowFromSubs_sound (hSubs_len i) (hMeta i)
  choose u hu_lt hpF hpR huS using hu_ex
  -- 2. Kronecker dot-product identity for every pair (i, j)
  have hdotU : ∀ i j : Fin dim,
      ((pF i * pR j) / shiftMid) % baseSlot = ∑ p : Fin dim, u i p * u j p := by
    intro i j
    rw [hpF i, hpR j, hshift]
    have hcap_bound : dim * (limbCap - 1) ^ 2 < baseSlot := by
      have h1 : dim * (limbCap - 1) ^ 2 ≤ 256 * (limbCap - 1) ^ 2 :=
        Nat.mul_le_mul_right _ hdim256
      have h2 : 256 * (limbCap - 1) ^ 2 < baseSlot := by decide
      omega
    exact kronecker_dot_eq hdim1 hdim256 (u i) (u j) (hu_lt i) (hu_lt j)
  -- 3. Define real Cholesky factor B i p = (u i p : ℝ) - (KB_nat : ℝ)
  let B : Fin dim → Fin dim → ℝ := fun i p => (u i p : ℝ) - (KB_nat : ℝ)
  have hBB_eq : ∀ i j : Fin dim,
      (∑ p : Fin dim, B i p * B j p) =
        ((∑ p : Fin dim, u i p * u j p : ℕ) : ℝ) + (dKB2 : ℝ) -
        (KB_nat : ℝ) * ((uS i + uS j : ℕ) : ℝ) := by
    intro i j
    dsimp [B]
    have hexp : ∀ p : Fin dim, ((u i p : ℝ) - (KB_nat : ℝ)) * ((u j p : ℝ) - (KB_nat : ℝ)) =
        ((u i p * u j p : ℕ) : ℝ) - (KB_nat : ℝ) * ((u i p : ℝ) + (u j p : ℝ)) + (KB_nat : ℝ) ^ 2 := by
      intro p; push_cast; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, huS i, huS j, hdKB2]
    push_cast; ring
  -- 4. Apply cholesky_gershgorin_psd!
  refine cholesky_gershgorin_psd (fun i j => (M_int i j : ℝ)) B (Q2 := (Q2_nat : ℝ)) (S := (S_nat : ℝ))
    (by norm_num [Q2_nat]) (by positivity) (fun i j => by exact_mod_cast hM_sym i j) ?_
  intro i
  obtain ⟨rLo, cutTree, hMi, hGersh_i⟩ := hRows i
  let Mrow : ℕ → ℤ := fun j =>
    (if isEven then baseEvenEntry sp i.val j else baseOddEntry sp i.val j) +
    getWordTree 11 ((i.val - rLo) * 256 + j) cutTree
  let dotUfn : ℕ → ℕ := fun j =>
    if hj : j < dim then ((pF i * pR ⟨j, hj⟩) / shiftMid) % baseSlot else 0
  let uSfn : ℕ → ℕ := fun j =>
    if hj : j < dim then uS ⟨j, hj⟩ else 0
  have hmatch_fn : ∀ g (hg : g < bRevGroups.length) m (hm : m < bRevGroups[g].length),
      dotUfn (0 + 16 * g + m) = ((pF i * bRevGroups[g][m]) / shiftMid) % baseSlot ∧
      uSfn (0 + 16 * g + m) = (uSumGroups[g]'(by omega))[m]'(by have := (hG_blk g hg).1; omega) := by
    intro g hg m hm
    obtain ⟨hj, hr, hu'⟩ := hG_match g hg m hm
    simp only [zero_add, dotUfn, uSfn, hj, ↓reduceDIte, hr, hu', and_self]
  have ⟨hpos_i, hsum_lt⟩ := gershRowAllBlocks_sound isEven sp cutTree S_nat dKB2 shiftMid rLo
    i.val (pF i) (uS i) Mrow dotUfn uSfn (fun _ => rfl) bRevGroups uSumGroups 0 0 []
    hG_len (by simpa using hG_le16) hG_blk hmatch_fn (fun h => absurd h (Nat.not_lt_zero _))
    (fun _ => by rw [zero_add, hG_flat]; exact i.isLt) hGersh_i
  simp only [List.sum_nil, zero_add, hG_flat] at hsum_lt
  -- Connect eij (Int) to E i j (Real)
  have he_eq : ∀ j : Fin dim,
      ((Int.ofNat Q2_nat * Mrow j.val + Int.ofNat (S_nat * KB_nat * (uS i + uSfn j.val)) -
        Int.ofNat (S_nat * (dotUfn j.val + dKB2)) : ℤ) : ℝ) =
      (Q2_nat : ℝ) * (M_int i j : ℝ) - (S_nat : ℝ) * ∑ p : Fin dim, B i p * B j p := by
    intro j
    have hMj : Mrow j.val = M_int i j := (hMi j).symm
    have hdU : dotUfn j.val = ∑ p : Fin dim, u i p * u j p := by
      dsimp only [dotUfn]; simp only [j.isLt, ↓reduceDIte]; exact hdotU i j
    have huSj : uSfn j.val = uS j := by dsimp [uSfn]; simp [j.isLt]
    rw [hMj, hdU, huSj, hBB_eq i j]
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  have hdiag_pos : (0 : ℝ) < (Q2_nat : ℝ) * (M_int i i : ℝ) - (S_nat : ℝ) * ∑ p : Fin dim, B i p * B i p := by
    rw [← he_eq i]; exact_mod_cast hpos_i
  have hdiag_abs : ((Int.ofNat Q2_nat * Mrow i.val + Int.ofNat (S_nat * KB_nat * (uS i + uSfn i.val)) -
        Int.ofNat (S_nat * (dotUfn i.val + dKB2))).natAbs : ℝ) =
      (Q2_nat : ℝ) * (M_int i i : ℝ) - (S_nat : ℝ) * ∑ p : Fin dim, B i p * B i p := by
    rw [← he_eq i, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos_i)]
  have hoff_eq : (∑ j ∈ Finset.univ.erase i,
        |(Q2_nat : ℝ) * (M_int i j : ℝ) - (S_nat : ℝ) * ∑ p : Fin dim, B i p * B j p|) =
      ((∑ m ∈ Finset.range dim,
          if m = i.val then 0
          else (Int.ofNat Q2_nat * Mrow m + Int.ofNat (S_nat * KB_nat * (uS i + uSfn m)) -
            Int.ofNat (S_nat * (dotUfn m + dKB2))).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, Nat.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ← he_eq j, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hoff_eq, ← hdiag_abs]
  exact le_of_lt (by exact_mod_cast hsum_lt)

/-! ### 6. Full Base Matrix `baseFullMat` & Exact EO Projection Equivalence -/

/-- Full-space linear-cross coefficient `tFull sp i`:
$T(i) = (\mu_{-i} - \mu_i) + (\mu_{n-i} - \mu_{i-n}) + 2 \sum_{k=1}^{n-1} (\mu_{k-i} - \mu_{i-k})$. -/
def tFull (sp : LeafSpec) (i : ℕ) : ℤ :=
  let n := sp.n
  (getMu sp (n - i) - getMu sp (n + i)) +
  (getMu sp (2 * n - i) - getMu sp i) +
  2 * ∑ k ∈ Finset.Ico 1 n, (getMu sp (n + k - i) - getMu sp (n + i - k))

lemma tFull_antisym (sp : LeafSpec) {i : ℕ} (hi : i ≤ sp.n) :
    tFull sp (sp.n - i) = -tFull sp i := by
  unfold tFull; dsimp only []
  have h1 : sp.n - (sp.n - i) = i := by omega
  have h2 : sp.n + (sp.n - i) = 2 * sp.n - i := by omega
  have h3 : 2 * sp.n - (sp.n - i) = sp.n + i := by omega
  have hsum : ∑ k ∈ Finset.Ico 1 sp.n, (getMu sp (sp.n + k - (sp.n - i)) - getMu sp (sp.n + (sp.n - i) - k)) =
      -(∑ k ∈ Finset.Ico 1 sp.n, (getMu sp (sp.n + k - i) - getMu sp (sp.n + i - k))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => sp.n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Ico] at hk1 hk2; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm
      exact ⟨sp.n - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      have e1 : sp.n + k - (sp.n - i) = sp.n + i - (sp.n - k) := by omega
      have e2 : sp.n + (sp.n - i) - k = sp.n + (sp.n - k) - i := by omega
      rw [e1, e2]; ring
  rw [hsum, h1, h2, h3]; ring

lemma tFull_step (sp : LeafSpec) {i : ℕ} (hi : i + 1 ≤ sp.n) :
    tFull sp (i + 1) =
      tFull sp i - (dmuPos sp (i + 1) + dmuPos sp i + dmuPos sp (sp.n - i) + dmuPos sp (sp.n - i - 1)) := by
  unfold tFull dmuPos; dsimp only []
  have hsum : ∑ k ∈ Finset.Ico 1 sp.n, (getMu sp (sp.n + k - (i + 1)) - getMu sp (sp.n + (i + 1) - k)) =
      (∑ k ∈ Finset.Ico 1 sp.n, (getMu sp (sp.n + k - i) - getMu sp (sp.n + i - k))) +
      (getMu sp (sp.n - i) - getMu sp (2 * sp.n - 1 - i)) -
      (getMu sp (sp.n + i) - getMu sp (i + 1)) := by
    simp_rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.Ico 1 sp.n, getMu sp (sp.n + k - (i + 1)) + getMu sp (2 * sp.n - 1 - i) =
        ∑ k ∈ Finset.Ico 1 sp.n, getMu sp (sp.n + k - i) + getMu sp (sp.n - i) := by
      by_cases h1n : 1 < sp.n
      · have hI : Finset.Ico 1 sp.n = insert 1 (Finset.Ico 2 sp.n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have s2 : Finset.Ico 1 sp.n = insert (sp.n - 1) (Finset.Ico 1 (sp.n - 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        conv_lhs => rw [hI, Finset.sum_insert (by simp)]
        conv_rhs => rw [s2, Finset.sum_insert (by simp)]
        have hbij : ∑ k ∈ Finset.Ico 2 sp.n, getMu sp (sp.n + k - (i + 1)) =
            ∑ k ∈ Finset.Ico 1 (sp.n - 1), getMu sp (sp.n + k - i) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
          · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Ico] at hk1 hk2; omega
          · intro m hm; simp only [Finset.mem_Ico] at hm
            exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
        rw [hbij]
        have e1 : sp.n + 1 - (i + 1) = sp.n - i := by omega
        have e2 : sp.n + (sp.n - 1) - i = 2 * sp.n - 1 - i := by omega
        rw [e1, e2]; ring
      · have hemp : Finset.Ico 1 sp.n = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        have e1 : 2 * sp.n - 1 - i = sp.n - i := by omega
        simp [hemp, e1]
    have hB : ∑ k ∈ Finset.Ico 1 sp.n, getMu sp (sp.n + (i + 1) - k) + getMu sp (i + 1) =
        ∑ k ∈ Finset.Ico 1 sp.n, getMu sp (sp.n + i - k) + getMu sp (sp.n + i) := by
      by_cases h1n : 1 < sp.n
      · have hI : Finset.Ico 1 sp.n = insert 1 (Finset.Ico 2 sp.n) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have s2 : Finset.Ico 1 sp.n = insert (sp.n - 1) (Finset.Ico 1 (sp.n - 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        conv_lhs => rw [hI, Finset.sum_insert (by simp)]
        conv_rhs => rw [s2, Finset.sum_insert (by simp)]
        have hbij : ∑ k ∈ Finset.Ico 2 sp.n, getMu sp (sp.n + (i + 1) - k) =
            ∑ k ∈ Finset.Ico 1 (sp.n - 1), getMu sp (sp.n + i - k) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
          · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Ico] at hk1 hk2; omega
          · intro m hm; simp only [Finset.mem_Ico] at hm
            exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
        rw [hbij]
        have e1 : sp.n + (i + 1) - 1 = sp.n + i := by omega
        have e2 : sp.n + i - (sp.n - 1) = i + 1 := by omega
        rw [e1, e2]; ring
      · have hemp : Finset.Ico 1 sp.n = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        have e1 : i + 1 = sp.n + i := by omega
        simp [hemp, e1]
    linarith
  have e1 : sp.n + (sp.n - i) = 2 * sp.n - i := by omega
  have e2 : sp.n - (sp.n - i) = i := by omega
  have e3 : sp.n + (sp.n - i - 1) = 2 * sp.n - 1 - i := by omega
  have e4 : sp.n - (sp.n - i - 1) = i + 1 := by omega
  have e5 : 2 * sp.n - (i + 1) = 2 * sp.n - 1 - i := by omega
  have e6 : sp.n - (i + 1) = sp.n - i - 1 := by omega
  have e7 : sp.n + (i + 1) = sp.n + i + 1 := by omega
  rw [hsum, e1, e2, e3, e4, e5, e6, e7]; ring

/-- Full `(n + 3) × (n + 3)` base symmetric integer matrix in `S = 48 n^4 Q_W` units. -/
def baseFullMat (sp : LeafSpec) (r c : ℕ) : ℤ :=
  let n := sp.n
  let nI : ℤ := Int.ofNat n
  let n2 : ℤ := nI * nI
  let n3 : ℤ := n2 * nI
  let n4 : ℤ := n2 * n2
  let alpI : ℤ := Int.ofNat sp.alpNat
  if r = 0 ∧ c = 0 then
    48 * n4 * Int.ofNat sp.g0Nat
  else if r = 1 ∧ c = 1 then
    48 * n4 * Int.ofNat sp.g2Nat
  else if r = 0 ∧ 2 ≤ c then
    let i := c - 2
    24 * n3 * tFull sp i + 48 * n2 * sp.betInt * (2 * Int.ofNat i - nI)
  else if 2 ≤ r ∧ c = 0 then
    let i := r - 2
    24 * n3 * tFull sp i + 48 * n2 * sp.betInt * (2 * Int.ofNat i - nI)
  else if r = 1 ∧ 2 ≤ c then
    let i := c - 2
    48 * n3 * (dmuPos sp (n - i) + dmuPos sp i) + 48 * n4 * sp.s1Int
  else if 2 ≤ r ∧ c = 1 then
    let i := r - 2
    48 * n3 * (dmuPos sp (n - i) + dmuPos sp i) + 48 * n4 * sp.s1Int
  else if 2 ≤ r ∧ 2 ≤ c then
    let i := r - 2
    let j := c - 2
    let sym_i := if i ≤ n - i then i else n - i
    let sym_j := if j ≤ n - j then j else n - j
    let core : ℤ :=
      24 * n4 * (getNu sp sym_i + getNu sp sym_j)
      + 192 * alpI * (2 * Int.ofNat i - nI) * (2 * Int.ofNat j - nI)
      - 48 * n3 * smu sp (absDiffNat i j)
    let diagExtra : ℤ :=
      if i = j then 48 * n4 * Int.ofNat (getLam sp sym_i) + 4 * Int.ofNat sp.varNum12 * nI * alpI
      else if (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0) then 4 * Int.ofNat sp.varNum12 * nI * alpI
      else 0
    core + diagExtra
  else 0

lemma baseFullMat_sym (sp : LeafSpec) (r c : ℕ) : baseFullMat sp r c = baseFullMat sp c r := by
  unfold baseFullMat
  by_cases hr0 : r = 0 <;> by_cases hc0 : c = 0
  · subst hr0; subst hc0; simp
  · subst hr0
    by_cases hc1 : c = 1
    · subst hc1; simp
    · have hc2 : 2 ≤ c := by omega
      simp [hc0, hc1, hc2]
  · subst hc0
    by_cases hr1 : r = 1
    · subst hr1; simp
    · have hr2 : 2 ≤ r := by omega
      simp [hr0, hr1, hr2]
  · by_cases hr1 : r = 1 <;> by_cases hc1 : c = 1
    · subst hr1; subst hc1; simp
    · subst hr1
      have hc2 : 2 ≤ c := by omega
      simp [hc0, hc1, hc2]
    · subst hc1
      have hr2 : 2 ≤ r := by omega
      simp [hr0, hr1, hr2]
    · have hr2 : 2 ≤ r := by omega
      have hc2 : 2 ≤ c := by omega
      simp only [hr0, hc0, hr1, hc1, hr2, hc2, and_self, and_false, false_and, ↓reduceIte]
      have habs : absDiffNat (r - 2) (c - 2) = absDiffNat (c - 2) (r - 2) := by
        unfold absDiffNat; split_ifs <;> omega
      rw [habs]
      by_cases heq : r - 2 = c - 2
      · simp only [heq, ↓reduceIte]
      · have heq' : c - 2 ≠ r - 2 := Ne.symm heq
        simp only [heq, heq', ↓reduceIte]
        have hor : ((r - 2 = 0 ∧ c - 2 = sp.n) ∨ (r - 2 = sp.n ∧ c - 2 = 0)) ↔
                   ((c - 2 = 0 ∧ r - 2 = sp.n) ∨ (c - 2 = sp.n ∧ r - 2 = 0)) := by tauto
        simp only [hor]; ring

lemma baseFullMat_refl_sym (sp : LeafSpec) {h : ℕ} (hn : sp.n = 2 * h) :
    (∀ i ≤ sp.n, baseFullMat sp 0 (2 + (sp.n - i)) = -baseFullMat sp 0 (2 + i)) ∧
    (∀ i ≤ sp.n, baseFullMat sp 1 (2 + (sp.n - i)) = baseFullMat sp 1 (2 + i)) ∧
    (∀ i ≤ sp.n, ∀ j ≤ sp.n, baseFullMat sp (2 + (sp.n - i)) (2 + (sp.n - j)) = baseFullMat sp (2 + i) (2 + j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold baseFullMat
    simp only [show ¬(0 = 1) by omega, show ¬(2 + (sp.n - i) = 0) by omega,
      show ¬(2 + (sp.n - i) = 1) by omega, show ¬(2 + i = 0) by omega,
      show ¬(2 + i = 1) by omega, show 2 ≤ 2 + (sp.n - i) by omega,
      show 2 ≤ 2 + i by omega, Nat.add_sub_cancel_left, and_true, and_false,
      ↓reduceIte]
    rw [tFull_antisym sp hi]
    have hcast : Int.ofNat (sp.n - i) = Int.ofNat sp.n - Int.ofNat i := Int.ofNat_sub hi
    rw [hcast]; ring
  · intro i hi
    unfold baseFullMat
    simp only [show ¬(1 = 0) by omega, show ¬(2 + (sp.n - i) = 0) by omega,
      show ¬(2 + (sp.n - i) = 1) by omega, show ¬(2 + i = 0) by omega,
      show ¬(2 + i = 1) by omega, show 2 ≤ 2 + (sp.n - i) by omega,
      show 2 ≤ 2 + i by omega, Nat.add_sub_cancel_left, and_true, and_false,
      ↓reduceIte]
    have hsub : sp.n - (sp.n - i) = i := by omega
    rw [hsub]; ring
  · intro i hi j hj
    unfold baseFullMat
    simp only [show ¬(2 + (sp.n - i) = 0) by omega, show ¬(2 + (sp.n - i) = 1) by omega,
      show ¬(2 + (sp.n - j) = 0) by omega, show ¬(2 + (sp.n - j) = 1) by omega,
      show ¬(2 + i = 0) by omega, show ¬(2 + i = 1) by omega,
      show ¬(2 + j = 0) by omega, show ¬(2 + j = 1) by omega,
      show 2 ≤ 2 + (sp.n - i) by omega, show 2 ≤ 2 + (sp.n - j) by omega,
      show 2 ≤ 2 + i by omega, show 2 ≤ 2 + j by omega,
      Nat.add_sub_cancel_left, and_true, and_false, ↓reduceIte]
    have hsym_i : (if sp.n - i ≤ sp.n - (sp.n - i) then sp.n - i else sp.n - (sp.n - i)) =
        (if i ≤ sp.n - i then i else sp.n - i) := by split_ifs <;> omega
    have hsym_j : (if sp.n - j ≤ sp.n - (sp.n - j) then sp.n - j else sp.n - (sp.n - j)) =
        (if j ≤ sp.n - j then j else sp.n - j) := by split_ifs <;> omega
    have habs : absDiffNat (sp.n - i) (sp.n - j) = absDiffNat i j := by
      unfold absDiffNat; split_ifs <;> omega
    have hci : Int.ofNat (sp.n - i) = Int.ofNat sp.n - Int.ofNat i := Int.ofNat_sub hi
    have hcj : Int.ofNat (sp.n - j) = Int.ofNat sp.n - Int.ofNat j := Int.ofNat_sub hj
    have heq_iff : (sp.n - i = sp.n - j) ↔ (i = j) := by omega
    have hcor_iff : ((sp.n - i = 0 ∧ sp.n - j = sp.n) ∨ (sp.n - i = sp.n ∧ sp.n - j = 0)) ↔
        ((i = 0 ∧ j = sp.n) ∨ (i = sp.n ∧ j = 0)) := by omega
    rw [hsym_i, hsym_j, habs, hci, hcj]
    simp only [heq_iff, hcor_iff]
    ring

/-! ### 7. Bounded-Depth Sums, `checkTChunks` Soundness, and Base EO-Projection -/

lemma pairSumInt_sum (xs : List ℤ) : (pairSumInt xs).sum = xs.sum := by
  match xs with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [pairSumInt, List.sum_cons, pairSumInt_sum rest]; ring

lemma pairSumInt_length (xs : List ℤ) : (pairSumInt xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => rfl
  | [_] => simp [pairSumInt]
  | _ :: _ :: rest =>
    simp only [pairSumInt, List.length_cons, pairSumInt_length rest]; omega

lemma treeSumInt16_eq_sum {xs : List ℤ} (h : xs.length ≤ 16) : treeSumInt16 xs = xs.sum := by
  unfold treeSumInt16
  have h1 := pairSumInt_length xs
  have h2 := pairSumInt_length (pairSumInt xs)
  have h3 := pairSumInt_length (pairSumInt (pairSumInt xs))
  have h4 := pairSumInt_length (pairSumInt (pairSumInt (pairSumInt xs)))
  have hlen : (pairSumInt (pairSumInt (pairSumInt (pairSumInt xs)))).length ≤ 1 := by omega
  have hsum : (pairSumInt (pairSumInt (pairSumInt (pairSumInt xs)))).sum = xs.sum := by
    rw [pairSumInt_sum, pairSumInt_sum, pairSumInt_sum, pairSumInt_sum]
  match hm : pairSumInt (pairSumInt (pairSumInt (pairSumInt xs))) with
  | [] => rw [hm] at hsum; simpa using hsum
  | [s] => rw [hm] at hsum; simpa using hsum
  | _ :: _ :: _ => rw [hm] at hlen; simp at hlen

lemma treeSumInt32_eq_sum {xs : List ℤ} (h : xs.length ≤ 32) : treeSumInt32 xs = xs.sum := by
  unfold treeSumInt32
  have h1 := pairSumInt_length xs
  have h2 := pairSumInt_length (pairSumInt xs)
  have h3 := pairSumInt_length (pairSumInt (pairSumInt xs))
  have h4 := pairSumInt_length (pairSumInt (pairSumInt (pairSumInt xs)))
  have h5 := pairSumInt_length (pairSumInt (pairSumInt (pairSumInt (pairSumInt xs))))
  have hlen : (pairSumInt (pairSumInt (pairSumInt (pairSumInt (pairSumInt xs))))).length ≤ 1 := by omega
  have hsum : (pairSumInt (pairSumInt (pairSumInt (pairSumInt (pairSumInt xs))))).sum = xs.sum := by
    rw [pairSumInt_sum, pairSumInt_sum, pairSumInt_sum, pairSumInt_sum, pairSumInt_sum]
  match hm : pairSumInt (pairSumInt (pairSumInt (pairSumInt (pairSumInt xs)))) with
  | [] => rw [hm] at hsum; simpa using hsum
  | [s] => rw [hm] at hsum; simpa using hsum
  | _ :: _ :: _ => rw [hm] at hlen; simp at hlen

private lemma sumRange32_go_len (f : ℕ → ℤ) : ∀ (len start : ℕ),
    (sumRange32.go f len start).length = len
  | 0, _ => rfl
  | k + 1, idx => by simp [sumRange32.go, sumRange32_go_len f k (idx + 1)]

private lemma sumRange32_go_sum (f : ℕ → ℤ) : ∀ (len start : ℕ),
    (sumRange32.go f len start).sum = ∑ k ∈ Finset.range len, f (start + k)
  | 0, _ => by simp [sumRange32.go]
  | k + 1, idx => by
    simp only [sumRange32.go, List.sum_cons, sumRange32_go_sum f k (idx + 1), Finset.sum_range_succ']
    have hsh : ∑ j ∈ Finset.range k, f (idx + 1 + j) = ∑ j ∈ Finset.range k, f (idx + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by congr 1; omega
    rw [hsh]; simp; ring

lemma sumRange32_eq_sum (f : ℕ → ℤ) (start len : ℕ) (hlen : len ≤ 32) :
    sumRange32 f start len = ∑ k ∈ Finset.range len, f (start + k) := by
  unfold sumRange32
  rw [treeSumInt32_eq_sum (by rw [sumRange32_go_len]; exact hlen), sumRange32_go_sum]

private lemma sumIntBounded_go_len (total : ℕ) (f : ℕ → ℤ) : ∀ (c base : ℕ),
    (sumIntBounded.go total f c base).length = c
  | 0, _ => rfl
  | c + 1, base => by simp [sumIntBounded.go, sumIntBounded_go_len total f c (base + 32)]

private lemma sumIntBounded_go_sum (total : ℕ) (f : ℕ → ℤ) : ∀ (c base : ℕ),
    total ≤ base + 32 * c →
    (sumIntBounded.go total f c base).sum = ∑ k ∈ Finset.range (total - base), f (base + k)
  | 0, base, hle => by
    have h0 : total - base = 0 := by omega
    simp [sumIntBounded.go, h0]
  | c + 1, base, hle => by
    simp only [sumIntBounded.go, List.sum_cons]
    by_cases hrem : total - base ≤ 32
    · have hlen_le : (if total - base ≤ 32 then total - base else 32) = total - base := by simp [hrem]
      rw [hlen_le, sumRange32_eq_sum f base (total - base) hrem,
          sumIntBounded_go_sum total f c (base + 32) (by omega)]
      have h0 : total - (base + 32) = 0 := by omega
      simp [h0]
    · have hlen_gt : (if total - base ≤ 32 then total - base else 32) = 32 := by simp [hrem]
      rw [hlen_gt, sumRange32_eq_sum f base 32 (le_refl 32),
          sumIntBounded_go_sum total f c (base + 32) (by omega)]
      have hsplit : total - base = 32 + (total - (base + 32)) := by omega
      rw [hsplit, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by congr 1; omega

lemma sumIntBounded_eq_sum (total : ℕ) (f : ℕ → ℤ) (htot : total ≤ 1024) :
    sumIntBounded total f = ∑ k ∈ Finset.range total, f k := by
  unfold sumIntBounded
  rw [treeSumInt32_eq_sum (by rw [sumIntBounded_go_len]; omega),
      sumIntBounded_go_sum total f ((total + 31) / 32) 0 (by omega)]
  simp

private lemma sumRangeNat32_go_len (f : ℕ → ℕ) : ∀ (len start : ℕ),
    (sumRangeNat32.go f len start).length = len
  | 0, _ => rfl
  | k + 1, idx => by simp [sumRangeNat32.go, sumRangeNat32_go_len f k (idx + 1)]

private lemma sumRangeNat32_go_sum (f : ℕ → ℕ) : ∀ (len start : ℕ),
    (sumRangeNat32.go f len start).sum = ∑ k ∈ Finset.range len, f (start + k)
  | 0, _ => by simp [sumRangeNat32.go]
  | k + 1, idx => by
    simp only [sumRangeNat32.go, List.sum_cons, sumRangeNat32_go_sum f k (idx + 1), Finset.sum_range_succ']
    have hsh : ∑ j ∈ Finset.range k, f (idx + 1 + j) = ∑ j ∈ Finset.range k, f (idx + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by congr 1; omega
    rw [hsh]; simp; omega

lemma sumRangeNat32_eq_sum (f : ℕ → ℕ) (start len : ℕ) (hlen : len ≤ 32) :
    sumRangeNat32 f start len = ∑ k ∈ Finset.range len, f (start + k) := by
  unfold sumRangeNat32
  rw [treeSum32_eq_sum (by rw [sumRangeNat32_go_len]; exact hlen), sumRangeNat32_go_sum]

private lemma sumNatBounded32_go_len (total : ℕ) (f : ℕ → ℕ) : ∀ (c base : ℕ),
    (sumNatBounded32.go total f c base).length = c
  | 0, _ => rfl
  | c + 1, base => by simp [sumNatBounded32.go, sumNatBounded32_go_len total f c (base + 32)]

private lemma sumNatBounded32_go_sum (total : ℕ) (f : ℕ → ℕ) : ∀ (c base : ℕ),
    total ≤ base + 32 * c →
    (sumNatBounded32.go total f c base).sum = ∑ k ∈ Finset.range (total - base), f (base + k)
  | 0, base, hle => by
    have h0 : total - base = 0 := by omega
    simp [sumNatBounded32.go, h0]
  | c + 1, base, hle => by
    simp only [sumNatBounded32.go, List.sum_cons]
    by_cases hrem : total - base ≤ 32
    · have hlen_le : (if total - base ≤ 32 then total - base else 32) = total - base := by simp [hrem]
      rw [hlen_le, sumRangeNat32_eq_sum f base (total - base) hrem,
          sumNatBounded32_go_sum total f c (base + 32) (by omega)]
      have h0 : total - (base + 32) = 0 := by omega
      simp [h0]
    · have hlen_gt : (if total - base ≤ 32 then total - base else 32) = 32 := by simp [hrem]
      rw [hlen_gt, sumRangeNat32_eq_sum f base 32 (le_refl 32),
          sumNatBounded32_go_sum total f c (base + 32) (by omega)]
      have hsplit : total - base = 32 + (total - (base + 32)) := by omega
      rw [hsplit, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by congr 1; omega

lemma sumNatBounded32_eq_sum (total : ℕ) (f : ℕ → ℕ) (htot : total ≤ 1024) :
    sumNatBounded32 total f = ∑ k ∈ Finset.range total, f k := by
  unfold sumNatBounded32
  rw [treeSum32_eq_sum (by rw [sumNatBounded32_go_len]; omega),
      sumNatBounded32_go_sum total f ((total + 31) / 32) 0 (by omega)]
  simp

private lemma sumRangeNat16_go_len (f : ℕ → ℕ) : ∀ (len start : ℕ),
    (sumRangeNat16.go f len start).length = len
  | 0, _ => rfl
  | k + 1, idx => by simp [sumRangeNat16.go, sumRangeNat16_go_len f k (idx + 1)]

private lemma sumRangeNat16_go_sum (f : ℕ → ℕ) : ∀ (len start : ℕ),
    (sumRangeNat16.go f len start).sum = ∑ k ∈ Finset.range len, f (start + k)
  | 0, _ => by simp [sumRangeNat16.go]
  | k + 1, idx => by
    simp only [sumRangeNat16.go, List.sum_cons, sumRangeNat16_go_sum f k (idx + 1), Finset.sum_range_succ']
    have hsh : ∑ j ∈ Finset.range k, f (idx + 1 + j) = ∑ j ∈ Finset.range k, f (idx + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by congr 1; omega
    rw [hsh]; simp; omega

lemma sumRangeNat16_eq_sum (f : ℕ → ℕ) (start len : ℕ) (hlen : len ≤ 16) :
    sumRangeNat16 f start len = ∑ k ∈ Finset.range len, f (start + k) := by
  unfold sumRangeNat16
  rw [treeSum16_eq_sum (by rw [sumRangeNat16_go_len]; exact hlen), sumRangeNat16_go_sum]

private lemma sumNatBounded16_go_len (total : ℕ) (f : ℕ → ℕ) : ∀ (c base : ℕ),
    (sumNatBounded16.go total f c base).length = c
  | 0, _ => rfl
  | c + 1, base => by simp [sumNatBounded16.go, sumNatBounded16_go_len total f c (base + 16)]

private lemma sumNatBounded16_go_sum (total : ℕ) (f : ℕ → ℕ) : ∀ (c base : ℕ),
    total ≤ base + 16 * c →
    (sumNatBounded16.go total f c base).sum = ∑ k ∈ Finset.range (total - base), f (base + k)
  | 0, base, hle => by
    have h0 : total - base = 0 := by omega
    simp [sumNatBounded16.go, h0]
  | c + 1, base, hle => by
    simp only [sumNatBounded16.go, List.sum_cons]
    by_cases hrem : total - base ≤ 16
    · have hlen_le : (if total - base ≤ 16 then total - base else 16) = total - base := by simp [hrem]
      rw [hlen_le, sumRangeNat16_eq_sum f base (total - base) hrem,
          sumNatBounded16_go_sum total f c (base + 16) (by omega)]
      have h0 : total - (base + 16) = 0 := by omega
      simp [h0]
    · have hlen_gt : (if total - base ≤ 16 then total - base else 16) = 16 := by simp [hrem]
      rw [hlen_gt, sumRangeNat16_eq_sum f base 16 (le_refl 16),
          sumNatBounded16_go_sum total f c (base + 16) (by omega)]
      have hsplit : total - base = 16 + (total - (base + 16)) := by omega
      rw [hsplit, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by congr 1; omega

lemma sumNatBounded16_eq_sum (total : ℕ) (f : ℕ → ℕ) (htot : total ≤ 256) :
    sumNatBounded16 total f = ∑ k ∈ Finset.range total, f k := by
  unfold sumNatBounded16
  rw [treeSum16_eq_sum (by rw [sumNatBounded16_go_len]; omega),
      sumNatBounded16_go_sum total f ((total + 15) / 16) 0 (by omega)]
  simp

private lemma checkTChunks_block_sound (checkStep : ℕ → Bool) : ∀ (len start : ℕ),
    checkTChunks.checkBlock checkStep len start = true →
    ∀ idx, start ≤ idx → idx < start + len → checkStep idx = true
  | 0, _, _, _, h1, h2 => by omega
  | k + 1, start, hok, idx, h1, h2 => by
    unfold checkTChunks.checkBlock at hok
    simp only [Bool.and_eq_true] at hok
    by_cases heq : idx = start
    · subst heq; exact hok.1
    · exact checkTChunks_block_sound checkStep k (start + 1) hok.2 idx (by omega) (by omega)

private lemma checkTChunks_all_sound (h : ℕ) (checkStep : ℕ → Bool) : ∀ (c base : ℕ),
    h - 1 ≤ base + 16 * c →
    checkTChunks.checkAll h checkStep c base = true →
    ∀ idx, base ≤ idx → idx < h - 1 → checkStep idx = true
  | 0, base, hle, _, idx, h1, h2 => by omega
  | c + 1, base, hle, hok, idx, h1, h2 => by
    unfold checkTChunks.checkAll at hok
    simp only [Bool.and_eq_true] at hok
    by_cases hrem : (h - 1) - base ≤ 16
    · have hlen : (if (h - 1) - base ≤ 16 then (h - 1) - base else 16) = (h - 1) - base := by simp [hrem]
      rw [hlen] at hok
      exact checkTChunks_block_sound checkStep ((h - 1) - base) base hok.1 idx h1 (by omega)
    · have hlen : (if (h - 1) - base ≤ 16 then (h - 1) - base else 16) = 16 := by simp [hrem]
      rw [hlen] at hok
      by_cases hlt : idx < base + 16
      · exact checkTChunks_block_sound checkStep 16 base hok.1 idx h1 hlt
      · exact checkTChunks_all_sound h checkStep c (base + 16) (by omega) hok.2 idx (by omega) h2

lemma checkTChunks_sound (sp : LeafSpec) {h : ℕ} (hn : sp.n = 2 * h) (hn_pos : 2 ≤ sp.n)
    (hn_le : sp.n ≤ 500) (hok : checkTChunks sp = true) :
    ∀ i < h, getT sp i = tFull sp i := by
  unfold checkTChunks at hok
  dsimp only [] at hok
  have hh : sp.n / 2 = h := by omega
  rw [hh] at hok
  by_cases h0 : (getT sp 0 == dmuPos sp sp.n + 2 * sumIntBounded (sp.n - 1) (fun k => dmuPos sp (k + 1))) = true
  · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have ht0 : getT sp 0 = tFull sp 0 := by
      rw [beq_iff_eq.mp h0, sumIntBounded_eq_sum (sp.n - 1) _ (by omega)]
      unfold tFull dmuPos; dsimp only []
      have hbij : ∑ k ∈ Finset.Ico 1 sp.n, (getMu sp (sp.n + k - 0) - getMu sp (sp.n + 0 - k)) =
          ∑ k ∈ Finset.range (sp.n - 1), (getMu sp (sp.n + (k + 1)) - getMu sp (sp.n - (k + 1))) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Ico] at hk1 hk2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Ico] at hk
          have hk1 : k - 1 + 1 = k := by omega
          simp [hk1]
      rw [hbij]
      have e1 : sp.n + sp.n = 2 * sp.n := by omega
      simp [e1]
    have hstep := checkTChunks_all_sound h
      (fun i => getT sp (i + 1) == getT sp i - (dmuPos sp (i + 1) + dmuPos sp i + dmuPos sp (sp.n - i) + dmuPos sp (sp.n - i - 1)))
      ((h - 1 + 15) / 16) 0 (by omega) hok
    intro i hi
    induction i with
    | zero => exact ht0
    | succ k ih =>
      have hs := beq_iff_eq.mp (hstep k (Nat.zero_le k) (by omega))
      rw [hs, ih (by omega), tFull_step sp (by omega)]
  · simp [h0] at hok

lemma baseFullMat_eo_odd (sp : LeafSpec) {h : ℕ} (hn : sp.n = 2 * h)
    (ht : ∀ i < h, getT sp i = tFull sp i) {r c : ℕ} (hr : r < h + 1) (hc : c < h + 1) :
    (baseOddEntry sp r c : ℝ) =
      if r = 0 ∧ c = 0 then (baseFullMat sp 0 0 : ℝ)
      else if r = 0 then (baseFullMat sp 0 (2 + (c - 1)) : ℝ) - (baseFullMat sp 0 (2 + (sp.n - (c - 1))) : ℝ)
      else if c = 0 then (baseFullMat sp (2 + (r - 1)) 0 : ℝ) - (baseFullMat sp (2 + (sp.n - (r - 1))) 0 : ℝ)
      else (baseFullMat sp (2 + (r - 1)) (2 + (c - 1)) : ℝ) - (baseFullMat sp (2 + (r - 1)) (2 + (sp.n - (c - 1))) : ℝ)
         - (baseFullMat sp (2 + (sp.n - (r - 1))) (2 + (c - 1)) : ℝ) + (baseFullMat sp (2 + (sp.n - (r - 1))) (2 + (sp.n - (c - 1))) : ℝ) := by
  have hint : baseOddEntry sp r c =
      if r = 0 ∧ c = 0 then baseFullMat sp 0 0
      else if r = 0 then baseFullMat sp 0 (2 + (c - 1)) - baseFullMat sp 0 (2 + (sp.n - (c - 1)))
      else if c = 0 then baseFullMat sp (2 + (r - 1)) 0 - baseFullMat sp (2 + (sp.n - (r - 1))) 0
      else baseFullMat sp (2 + (r - 1)) (2 + (c - 1)) - baseFullMat sp (2 + (r - 1)) (2 + (sp.n - (c - 1)))
         - baseFullMat sp (2 + (sp.n - (r - 1))) (2 + (c - 1)) + baseFullMat sp (2 + (sp.n - (r - 1))) (2 + (sp.n - (c - 1))) := by
    have ⟨h0z, _, hzz⟩ := baseFullMat_refl_sym sp hn
    by_cases hr0 : r = 0 <;> by_cases hc0 : c = 0
    · subst hr0; subst hc0; simp [baseOddEntry, baseFullMat]
    · subst hr0
      have hc1 : c - 1 < h := by omega
      simp only [hc0, and_false, ↓reduceIte]
      rw [h0z (c - 1) (by omega)]
      unfold baseOddEntry baseFullMat
      simp only [beq_self_eq_true, beq_eq_false_iff_ne.mpr hc0, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        show ¬(0 = 1) by omega, show ¬(2 + (c - 1) = 0) by omega,
        show 2 ≤ 2 + (c - 1) by omega, Nat.add_sub_cancel_left, and_true, and_false, false_and]
      rw [ht (c - 1) hc1]; ring
    · subst hc0
      have hr1 : r - 1 < h := by omega
      simp only [hr0, ↓reduceIte]
      rw [baseFullMat_sym sp (2 + (r - 1)) 0, baseFullMat_sym sp (2 + (sp.n - (r - 1))) 0,
          h0z (r - 1) (by omega)]
      unfold baseOddEntry baseFullMat
      simp only [beq_self_eq_true, beq_eq_false_iff_ne.mpr hr0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        show ¬(0 = 1) by omega, show ¬(2 + (r - 1) = 0) by omega,
        show 2 ≤ 2 + (r - 1) by omega, Nat.add_sub_cancel_left, and_true, and_false, false_and]
      rw [ht (r - 1) hr1]; ring
    · have hr1 : r - 1 < h := by omega
      have hc1 : c - 1 < h := by omega
      simp only [hr0, hc0, and_false, ↓reduceIte]
      have hs1 := hzz (r - 1) (by omega) (c - 1) (by omega)
      have hs2 := hzz (r - 1) (by omega) (sp.n - (c - 1)) (by omega)
      have hnn : sp.n - (sp.n - (c - 1)) = c - 1 := by omega
      rw [hnn] at hs2
      rw [hs1, hs2]
      unfold baseOddEntry baseFullMat
      simp only [beq_eq_false_iff_ne.mpr hr0, beq_eq_false_iff_ne.mpr hc0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        show ¬(2 + (r - 1) = 0) by omega, show ¬(2 + (r - 1) = 1) by omega,
        show ¬(2 + (c - 1) = 0) by omega, show ¬(2 + (c - 1) = 1) by omega,
        show ¬(2 + (sp.n - (c - 1)) = 0) by omega, show ¬(2 + (sp.n - (c - 1)) = 1) by omega,
        show 2 ≤ 2 + (r - 1) by omega, show 2 ≤ 2 + (c - 1) by omega,
        show 2 ≤ 2 + (sp.n - (c - 1)) by omega, Nat.add_sub_cancel_left, and_true, and_false]
      have hsi : (if r - 1 ≤ sp.n - (r - 1) then r - 1 else sp.n - (r - 1)) = r - 1 := by split_ifs <;> omega
      have hsj : (if c - 1 ≤ sp.n - (c - 1) then c - 1 else sp.n - (c - 1)) = c - 1 := by split_ifs <;> omega
      have hsj' : (if sp.n - (c - 1) ≤ sp.n - (sp.n - (c - 1)) then sp.n - (c - 1) else sp.n - (sp.n - (c - 1))) = c - 1 := by
        split_ifs <;> omega
      have habs' : absDiffNat (r - 1) (sp.n - (c - 1)) = sp.n - (r - 1) - (c - 1) := by
        unfold absDiffNat; split_ifs <;> omega
      have hcj' : Int.ofNat (sp.n - (c - 1)) = Int.ofNat sp.n - Int.ofNat (c - 1) := Int.ofNat_sub (by omega)
      have hne_cross : ¬(r - 1 = sp.n - (c - 1)) := by omega
      have hcor1 : ¬((r - 1 = 0 ∧ c - 1 = sp.n) ∨ (r - 1 = sp.n ∧ c - 1 = 0)) := by omega
      have hcor2 : ((r - 1 = 0 ∧ sp.n - (c - 1) = sp.n) ∨ (r - 1 = sp.n ∧ sp.n - (c - 1) = 0)) ↔ (r - 1 = 0 ∧ c - 1 = 0) := by omega
      rw [hsi, hsj, hsj', habs', hcj']
      simp only [hne_cross, hcor1, hcor2, ↓reduceIte]
      by_cases hij : r - 1 = c - 1
      · simp only [hij, beq_self_eq_true, ↓reduceIte]
        by_cases hj0 : c - 1 = 0 <;> simp [hj0] <;> ring
      · have hnot0 : ¬(r - 1 = 0 ∧ c - 1 = 0) := by omega
        simp only [hij, beq_eq_false_iff_ne.mpr hij, hnot0, Bool.false_eq_true, ↓reduceIte]; ring
  rw [hint]; split_ifs <;> push_cast <;> rfl

lemma baseFullMat_eo_even (sp : LeafSpec) {h : ℕ} (hn : sp.n = 2 * h)
    {r c : ℕ} (hr : r < h + 2) (hc : c < h + 2) :
    (baseEvenEntry sp r c : ℝ) =
      if r = 0 ∧ c = 0 then (baseFullMat sp 1 1 : ℝ)
      else if r = 0 then
        if c - 1 = h then (baseFullMat sp 1 (2 + h) : ℝ)
        else (baseFullMat sp 1 (2 + (c - 1)) : ℝ) + (baseFullMat sp 1 (2 + (sp.n - (c - 1))) : ℝ)
      else if c = 0 then
        if r - 1 = h then (baseFullMat sp (2 + h) 1 : ℝ)
        else (baseFullMat sp (2 + (r - 1)) 1 : ℝ) + (baseFullMat sp (2 + (sp.n - (r - 1))) 1 : ℝ)
      else if r - 1 = h ∧ c - 1 = h then (baseFullMat sp (2 + h) (2 + h) : ℝ)
      else if r - 1 = h then (baseFullMat sp (2 + h) (2 + (c - 1)) : ℝ) + (baseFullMat sp (2 + h) (2 + (sp.n - (c - 1))) : ℝ)
      else if c - 1 = h then (baseFullMat sp (2 + (r - 1)) (2 + h) : ℝ) + (baseFullMat sp (2 + (sp.n - (r - 1))) (2 + h) : ℝ)
      else (baseFullMat sp (2 + (r - 1)) (2 + (c - 1)) : ℝ) + (baseFullMat sp (2 + (r - 1)) (2 + (sp.n - (c - 1))) : ℝ)
         + (baseFullMat sp (2 + (sp.n - (r - 1))) (2 + (c - 1)) : ℝ) + (baseFullMat sp (2 + (sp.n - (r - 1))) (2 + (sp.n - (c - 1))) : ℝ) := by
  have hint : baseEvenEntry sp r c =
      if r = 0 ∧ c = 0 then baseFullMat sp 1 1
      else if r = 0 then
        if c - 1 = h then baseFullMat sp 1 (2 + h)
        else baseFullMat sp 1 (2 + (c - 1)) + baseFullMat sp 1 (2 + (sp.n - (c - 1)))
      else if c = 0 then
        if r - 1 = h then baseFullMat sp (2 + h) 1
        else baseFullMat sp (2 + (r - 1)) 1 + baseFullMat sp (2 + (sp.n - (r - 1))) 1
      else if r - 1 = h ∧ c - 1 = h then baseFullMat sp (2 + h) (2 + h)
      else if r - 1 = h then baseFullMat sp (2 + h) (2 + (c - 1)) + baseFullMat sp (2 + h) (2 + (sp.n - (c - 1)))
      else if c - 1 = h then baseFullMat sp (2 + (r - 1)) (2 + h) + baseFullMat sp (2 + (sp.n - (r - 1))) (2 + h)
      else baseFullMat sp (2 + (r - 1)) (2 + (c - 1)) + baseFullMat sp (2 + (r - 1)) (2 + (sp.n - (c - 1)))
         + baseFullMat sp (2 + (sp.n - (r - 1))) (2 + (c - 1)) + baseFullMat sp (2 + (sp.n - (r - 1))) (2 + (sp.n - (c - 1))) := by
    have ⟨_, h1z, hzz⟩ := baseFullMat_refl_sym sp hn
    have hh : sp.n / 2 = h := by omega
    by_cases hr0 : r = 0 <;> by_cases hc0 : c = 0
    · subst hr0; subst hc0; simp [baseEvenEntry, baseFullMat]
    · subst hr0
      simp only [hc0, and_false, ↓reduceIte]
      by_cases hch : c - 1 = h
      · simp only [hch, ↓reduceIte]
        unfold baseEvenEntry baseFullMat
        simp only [hh, beq_self_eq_true, beq_eq_false_iff_ne.mpr hc0, hch, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          show ¬(1 = 0) by omega, show ¬(2 + h = 0) by omega, show ¬(2 + h = 1) by omega,
          show 2 ≤ 2 + h by omega, Nat.add_sub_cancel_left, and_true, and_false]
        have hnh : sp.n - h = h := by omega
        rw [hnh]; ring
      · simp only [hch, ↓reduceIte]
        rw [h1z (c - 1) (by omega)]
        unfold baseEvenEntry baseFullMat
        simp only [hh, beq_self_eq_true, beq_eq_false_iff_ne.mpr hc0, beq_eq_false_iff_ne.mpr hch, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          show ¬(1 = 0) by omega, show ¬(2 + (c - 1) = 0) by omega, show ¬(2 + (c - 1) = 1) by omega,
          show 2 ≤ 2 + (c - 1) by omega, Nat.add_sub_cancel_left, and_true, and_false]
        ring
    · subst hc0
      simp only [hr0, ↓reduceIte]
      by_cases hrh : r - 1 = h
      · simp only [hrh, ↓reduceIte]
        unfold baseEvenEntry baseFullMat
        simp only [hh, beq_self_eq_true, beq_eq_false_iff_ne.mpr hr0, hrh, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show ¬(1 = 0) by omega, show ¬(2 + h = 0) by omega, show ¬(2 + h = 1) by omega,
          show 2 ≤ 2 + h by omega, Nat.add_sub_cancel_left, and_true, and_false, false_and]
        have hnh : sp.n - h = h := by omega
        rw [hnh]; ring
      · simp only [hrh, ↓reduceIte]
        rw [baseFullMat_sym sp (2 + (r - 1)) 1, baseFullMat_sym sp (2 + (sp.n - (r - 1))) 1,
            h1z (r - 1) (by omega)]
        unfold baseEvenEntry baseFullMat
        simp only [hh, beq_self_eq_true, beq_eq_false_iff_ne.mpr hr0, beq_eq_false_iff_ne.mpr hrh, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show ¬(1 = 0) by omega, show ¬(2 + (r - 1) = 0) by omega, show ¬(2 + (r - 1) = 1) by omega,
          show 2 ≤ 2 + (r - 1) by omega, Nat.add_sub_cancel_left, and_true, and_false]
        ring
    · simp only [hr0, hc0, and_false, ↓reduceIte]
      have h2h : 2 * Int.ofNat h - Int.ofNat sp.n = 0 := by
        simp only [Int.ofNat_eq_natCast, hn]; push_cast; ring
      by_cases hrh : r - 1 = h <;> by_cases hch : c - 1 = h
      · simp only [hrh, hch, and_self, ↓reduceIte]
        unfold baseEvenEntry baseFullMat
        simp only [hh, beq_eq_false_iff_ne.mpr hr0, beq_eq_false_iff_ne.mpr hc0, hrh, hch, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show ¬(2 + h = 0) by omega, show ¬(2 + h = 1) by omega, show 2 ≤ 2 + h by omega,
          Nat.add_sub_cancel_left, and_true, and_false]
        have hsh : (if h ≤ sp.n - h then h else sp.n - h) = h := by split_ifs <;> omega
        have habs : absDiffNat h h = 0 := by unfold absDiffNat; simp
        rw [hsh, habs, h2h]; simp; ring
      · simp only [hrh, hch, and_false, ↓reduceIte]
        have hc1 : c - 1 < h := by omega
        have hsym := hzz h (by omega) (c - 1) (by omega)
        have hnh : sp.n - h = h := by omega
        rw [hnh] at hsym; rw [hsym]
        unfold baseEvenEntry baseFullMat
        simp only [hh, beq_eq_false_iff_ne.mpr hr0, beq_eq_false_iff_ne.mpr hc0, hrh, beq_self_eq_true, beq_eq_false_iff_ne.mpr hch, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show ¬(2 + h = 0) by omega, show ¬(2 + h = 1) by omega,
          show ¬(2 + (c - 1) = 0) by omega, show ¬(2 + (c - 1) = 1) by omega,
          show 2 ≤ 2 + h by omega, show 2 ≤ 2 + (c - 1) by omega,
          Nat.add_sub_cancel_left, and_true, and_false]
        have hsh : (if h ≤ sp.n - h then h else sp.n - h) = h := by split_ifs <;> omega
        have hsj : (if c - 1 ≤ sp.n - (c - 1) then c - 1 else sp.n - (c - 1)) = c - 1 := by split_ifs <;> omega
        have habs : absDiffNat h (c - 1) = h - (c - 1) := by unfold absDiffNat; split_ifs <;> omega
        have hne : ¬(h = c - 1) := by omega
        have hcor : ¬((h = 0 ∧ c - 1 = sp.n) ∨ (h = sp.n ∧ c - 1 = 0)) := by omega
        rw [hsh, hsj, habs, h2h]
        simp only [hne, hcor, ↓reduceIte]; ring
      · simp only [hrh, hch, false_and, ↓reduceIte]
        have hr1 : r - 1 < h := by omega
        have hsym := hzz (r - 1) (by omega) h (by omega)
        have hnh : sp.n - h = h := by omega
        rw [hnh] at hsym; rw [hsym]
        unfold baseEvenEntry baseFullMat
        simp only [hh, beq_eq_false_iff_ne.mpr hr0, beq_eq_false_iff_ne.mpr hc0, hch, beq_self_eq_true, beq_eq_false_iff_ne.mpr hrh, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show ¬(2 + h = 0) by omega, show ¬(2 + h = 1) by omega,
          show ¬(2 + (r - 1) = 0) by omega, show ¬(2 + (r - 1) = 1) by omega,
          show 2 ≤ 2 + h by omega, show 2 ≤ 2 + (r - 1) by omega,
          Nat.add_sub_cancel_left, and_true, and_false]
        have hsh : (if h ≤ sp.n - h then h else sp.n - h) = h := by split_ifs <;> omega
        have hsi : (if r - 1 ≤ sp.n - (r - 1) then r - 1 else sp.n - (r - 1)) = r - 1 := by split_ifs <;> omega
        have habs : absDiffNat (r - 1) h = h - (r - 1) := by unfold absDiffNat; split_ifs <;> omega
        have hne : ¬(r - 1 = h) := by omega
        have hcor : ¬((r - 1 = 0 ∧ h = sp.n) ∨ (r - 1 = sp.n ∧ h = 0)) := by omega
        rw [hsh, hsi, habs, h2h]
        simp only [hne, hcor, ↓reduceIte]; ring
      · simp only [hrh, hch, and_false, ↓reduceIte]
        have hr1 : r - 1 < h := by omega
        have hc1 : c - 1 < h := by omega
        have hs1 := hzz (r - 1) (by omega) (c - 1) (by omega)
        have hs2 := hzz (r - 1) (by omega) (sp.n - (c - 1)) (by omega)
        have hnn : sp.n - (sp.n - (c - 1)) = c - 1 := by omega
        rw [hnn] at hs2; rw [hs1, hs2]
        unfold baseEvenEntry baseFullMat
        simp only [hh, beq_eq_false_iff_ne.mpr hr0, beq_eq_false_iff_ne.mpr hc0, beq_eq_false_iff_ne.mpr hrh, beq_eq_false_iff_ne.mpr hch, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          show ¬(2 + (r - 1) = 0) by omega, show ¬(2 + (r - 1) = 1) by omega,
          show ¬(2 + (c - 1) = 0) by omega, show ¬(2 + (c - 1) = 1) by omega,
          show ¬(2 + (sp.n - (c - 1)) = 0) by omega, show ¬(2 + (sp.n - (c - 1)) = 1) by omega,
          show 2 ≤ 2 + (r - 1) by omega, show 2 ≤ 2 + (c - 1) by omega,
          show 2 ≤ 2 + (sp.n - (c - 1)) by omega, Nat.add_sub_cancel_left, and_true, and_false]
        have hsi : (if r - 1 ≤ sp.n - (r - 1) then r - 1 else sp.n - (r - 1)) = r - 1 := by split_ifs <;> omega
        have hsj : (if c - 1 ≤ sp.n - (c - 1) then c - 1 else sp.n - (c - 1)) = c - 1 := by split_ifs <;> omega
        have hsj' : (if sp.n - (c - 1) ≤ sp.n - (sp.n - (c - 1)) then sp.n - (c - 1) else sp.n - (sp.n - (c - 1))) = c - 1 := by
          split_ifs <;> omega
        have habs' : absDiffNat (r - 1) (sp.n - (c - 1)) = sp.n - (r - 1) - (c - 1) := by
          unfold absDiffNat; split_ifs <;> omega
        have hcj' : Int.ofNat (sp.n - (c - 1)) = Int.ofNat sp.n - Int.ofNat (c - 1) := Int.ofNat_sub (by omega)
        have hne_cross : ¬(r - 1 = sp.n - (c - 1)) := by omega
        have hcor1 : ¬((r - 1 = 0 ∧ c - 1 = sp.n) ∨ (r - 1 = sp.n ∧ c - 1 = 0)) := by omega
        have hcor2 : ((r - 1 = 0 ∧ sp.n - (c - 1) = sp.n) ∨ (r - 1 = sp.n ∧ sp.n - (c - 1) = 0)) ↔ (r - 1 = 0 ∧ c - 1 = 0) := by omega
        rw [hsi, hsj, hsj', habs', hcj']
        simp only [hne_cross, hcor1, hcor2, ↓reduceIte]
        by_cases hij : r - 1 = c - 1
        · simp only [hij, beq_self_eq_true, ↓reduceIte]
          by_cases hj0 : c - 1 = 0 <;> simp [hj0] <;> ring
        · have hnot0 : ¬(r - 1 = 0 ∧ c - 1 = 0) := by omega
          simp only [hij, beq_eq_false_iff_ne.mpr hij, hnot0, Bool.false_eq_true, ↓reduceIte]; ring
  rw [hint]; split_ifs <;> push_cast <;> rfl

/-! ### 8. Cut Matrix Semantics (`dirMat`/`symMat`), Band-Tree & Quarter-Split Row-1 Soundness -/

def dirMat (r0 c0 : ℕ) (d : ℤ) (r c : ℕ) : ℤ :=
  if r = r0 ∧ c = c0 then d else 0

def symMat (r0 c0 : ℕ) (d : ℤ) (r c : ℕ) : ℤ :=
  dirMat r0 c0 d r c + dirMat c0 r0 d r c

lemma symMat_sym (r0 c0 : ℕ) (d : ℤ) (r c : ℕ) :
    symMat r0 c0 d r c = symMat r0 c0 d c r := by
  unfold symMat dirMat
  split_ifs <;> omega

lemma wf_addBandDir {rLo rHi r0 c0 : ℕ} {d : ℤ} {t : WordTree} (ht : WFWordTree 11 t) :
    WFWordTree 11 (addBandDir rLo rHi r0 c0 d t) := by
  unfold addBandDir
  split_ifs
  · exact wf_addWordTree 11 _ _ ht
  · exact ht

lemma wf_addBandSym {rLo rHi r0 c0 : ℕ} {d : ℤ} {t : WordTree} (ht : WFWordTree 11 t) :
    WFWordTree 11 (addBandSym rLo rHi r0 c0 d t) :=
  wf_addBandDir (wf_addBandDir ht)

lemma getWordTree_addBandDir {rLo rHi r0 c0 r c : ℕ} {d : ℤ} {t : WordTree}
    (ht : WFWordTree 11 t) (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8)
    (hc : c < 256) (hc0 : c0 < 256) :
    getWordTree 11 ((r - rLo) * 256 + c) (addBandDir rLo rHi r0 c0 d t) =
      getWordTree 11 ((r - rLo) * 256 + c) t + dirMat r0 c0 d r c := by
  unfold addBandDir dirMat
  by_cases hd : d = 0
  · subst hd; simp
  · by_cases hband0 : rLo ≤ r0 ∧ r0 < rHi
    · have hcond : (d != 0 && decide (rLo ≤ r0) && decide (r0 < rHi)) = true := by
        simp [hd, hband0.1, hband0.2]
      simp only [hcond, ↓reduceIte]
      rw [getWordTree_addWordTree 11 ((r0 - rLo) * 256 + c0) ((r - rLo) * 256 + c) d ht (by omega) (by omega)]
      have heq_iff : ((r - rLo) * 256 + c = (r0 - rLo) * 256 + c0) ↔ (r = r0 ∧ c = c0) := by omega
      simp only [heq_iff]
    · have hcond : (d != 0 && decide (rLo ≤ r0) && decide (r0 < rHi)) = false := by
        simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
        by_cases h1 : rLo ≤ r0
        · exact Or.inr (fun h2 => hband0 ⟨h1, h2⟩)
        · exact Or.inl (Or.inr h1)
      have hne : ¬(r = r0 ∧ c = c0) := by
        rintro ⟨rfl, _⟩; exact hband0 ⟨hrLo, hrHi⟩
      simp [hcond, hne]

lemma getWordTree_addBandSym {rLo rHi r0 c0 r c : ℕ} {d : ℤ} {t : WordTree}
    (ht : WFWordTree 11 t) (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8)
    (hc : c < 256) (hr0 : r0 < 256) (hc0 : c0 < 256) :
    getWordTree 11 ((r - rLo) * 256 + c) (addBandSym rLo rHi r0 c0 d t) =
      getWordTree 11 ((r - rLo) * 256 + c) t + symMat r0 c0 d r c := by
  unfold addBandSym symMat
  rw [getWordTree_addBandDir (wf_addBandDir ht) hrLo hrHi hband hc hr0,
      getWordTree_addBandDir ht hrLo hrHi hband hc hc0]
  ring

def subZPairMat (isEven : Bool) (n h a b : ℕ) (delta : ℤ) (r c : ℕ) : ℤ :=
  if isEven then
    symMat (evenRow n a) (evenRow n b) (-delta) r c
  else
    let (oa, sa) := oddRowSign n h a
    let (ob, sb) := oddRowSign n h b
    if sa == 0 || sb == 0 then 0
    else symMat oa ob (-(sa * sb * delta)) r c

def subRow0ZMat (isEven : Bool) (n h a : ℕ) (delta : ℤ) (r c : ℕ) : ℤ :=
  if isEven then 0
  else
    let (oa, sa) := oddRowSign n h a
    if sa == 0 then 0
    else symMat 0 oa (-(sa * delta)) r c

def subRow1ZMat (isEven : Bool) (n _h a : ℕ) (delta : ℤ) (r c : ℕ) : ℤ :=
  if !isEven then 0
  else symMat 0 (evenRow n a) (-delta) r c

def hypPairMat (isEven : Bool) (n h : ℕ) (hw : ℤ) (terms : List (ℕ × ℤ)) (r c : ℕ) : ℤ :=
  (terms.map fun (vp, cp) =>
    let (rp, sp) := if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp
    if sp == 0 then 0
    else
      (terms.map fun (vq, cq) =>
        if vq == vp then 0
        else
          let (rq, sq) := if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq
          if sq == 0 then 0
          else dirMat rp rq (-(sp * sq * cp * cq * hw)) r c).sum).sum

def hypWbMat (isEven : Bool) (n h : ℕ) (sb bw hw : ℤ) (terms : List (ℕ × ℤ)) (r c : ℕ) : ℤ :=
  if sb == 0 || (if isEven then sb == -1 else sb == 1) then 0
  else
    (terms.map fun (v, cv) =>
      let sg := bw * cv
      if isEven then symMat 1 (evenRow n v) (-(2 * sg * hw)) r c
      else
        let (ov, sv) := oddRowSign n h v
        if sv == 0 then 0
        else symMat 1 ov (-(2 * sv * sg * hw)) r c).sum

def applyHypInstanceMat (isEven : Bool) (n h : ℕ) (sb bw hw : ℤ)
    (terms : List (ℕ × ℤ)) (r c : ℕ) : ℤ :=
  hypPairMat isEven n h hw terms r c + hypWbMat isEven n h sb bw hw terms r c

def evalOrbitMat (isEven : Bool) (n h : ℕ) (n4 : ℤ) (orb : CutOrbit) (r c : ℕ) : ℤ :=
  match orb with
  | .hyp isSelf sb bw terms wq =>
    let hw : ℤ := 24 * n4 * Int.ofNat wq
    let m1 := applyHypInstanceMat isEven n h sb bw hw terms r c
    if isSelf then m1
    else
      let termsR := terms.reverse.map (fun (v, cv) => (n - v, cv))
      let bwR := if sb != 0 then sb * bw else 0
      m1 + applyHypInstanceMat isEven n h sb bwR hw termsR r c
  | .bnd isSelf a b sgn wq =>
    let hw : ℤ := 24 * n4 * Int.ofNat wq
    if a == 0 && b == n && isSelf then
      subZPairMat isEven n h 0 n (sgn * hw) r c
    else
      subZPairMat isEven n h 0 b (sgn * hw) r c + subZPairMat isEven n h (n - b) n (sgn * hw) r c
  | .dbnd isSelf typ i sa sb wq =>
    let hw : ℤ := 24 * n4 * Int.ofNat wq
    let qw : ℤ := 12 * n4 * Int.ofNat wq
    if typ == 1 then
      subRow0ZMat isEven n h 0 (sa * hw) r c
      + subRow0ZMat isEven n h i (sb * qw) r c
      + subRow1ZMat isEven n h i (-(sb * hw)) r c
      + subZPairMat isEven n h 0 i (sa * sb * hw) r c
      + subRow0ZMat isEven n h n ((-sa) * hw) r c
      + subRow0ZMat isEven n h (n - i) ((-sb) * qw) r c
      + subRow1ZMat isEven n h (n - i) ((-sb) * hw) r c
      + subZPairMat isEven n h n (n - i) ((-sa) * (-sb) * hw) r c
    else if typ == 3 && isSelf then
      subRow0ZMat isEven n h 0 (sa * qw) r c
      + subRow0ZMat isEven n h n (sb * qw) r c
      + subRow1ZMat isEven n h 0 (sa * hw) r c
      + subRow1ZMat isEven n h n (-(sb * hw)) r c
      + subZPairMat isEven n h 0 n (sa * sb * hw) r c
    else
      subZPairMat isEven n h 0 n hw r c + subZPairMat isEven n h 0 n hw r c

def evalAllOrbitsMat (isEven : Bool) (n : ℕ) (batches : List (List (List CutOrbit))) (r c : ℕ) : ℤ :=
  let h := n / 2
  let n4 : ℤ := Int.ofNat (n ^ 4)
  (batches.map fun grp =>
    (grp.map fun sub =>
      (sub.map fun orb => evalOrbitMat isEven n h n4 orb r c).sum).sum).sum

lemma subZPairMat_sym (isEven : Bool) (n h a b : ℕ) (delta : ℤ) (r c : ℕ) :
    subZPairMat isEven n h a b delta r c = subZPairMat isEven n h a b delta c r := by
  unfold subZPairMat; dsimp only []
  cases isEven
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · rfl
    · exact symMat_sym _ _ _ _ _
  · simp only [↓reduceIte]; exact symMat_sym _ _ _ _ _

lemma subRow0ZMat_sym (isEven : Bool) (n h a : ℕ) (delta : ℤ) (r c : ℕ) :
    subRow0ZMat isEven n h a delta r c = subRow0ZMat isEven n h a delta c r := by
  unfold subRow0ZMat; dsimp only []
  cases isEven
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · rfl
    · exact symMat_sym _ _ _ _ _
  · simp

lemma subRow1ZMat_sym (isEven : Bool) (n h a : ℕ) (delta : ℤ) (r c : ℕ) :
    subRow1ZMat isEven n h a delta r c = subRow1ZMat isEven n h a delta c r := by
  unfold subRow1ZMat
  cases isEven
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact symMat_sym _ _ _ _ _

lemma hypWbMat_sym (isEven : Bool) (n h : ℕ) (sb bw hw : ℤ) (terms : List (ℕ × ℤ)) (r c : ℕ) :
    hypWbMat isEven n h sb bw hw terms r c = hypWbMat isEven n h sb bw hw terms c r := by
  unfold hypWbMat; dsimp only []
  by_cases hskip : (sb == 0 || (if isEven then sb == -1 else sb == 1)) = true
  · simp [hskip]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rcases p with ⟨v, cv⟩; dsimp only []
    cases isEven
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rfl
      · exact symMat_sym _ _ _ _ _
    · simp only [↓reduceIte]; exact symMat_sym _ _ _ _ _

lemma list_sum_map_swap {α β : Type*} (l1 : List α) (l2 : List β) (f : α → β → ℤ) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum =
    (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm; exact List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
  | cons a l1 ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction l2 with
    | nil => simp
    | cons b l2 ih2 =>
      simp only [List.map_cons, List.sum_cons] at ih2 ⊢
      linarith

lemma hypPairMat_sym (isEven : Bool) (n h : ℕ) (hw : ℤ) (terms : List (ℕ × ℤ)) (r c : ℕ) :
    hypPairMat isEven n h hw terms r c = hypPairMat isEven n h hw terms c r := by
  unfold hypPairMat
  have hpush : ∀ (r' c' : ℕ),
      (terms.map fun (vp, cp) =>
        let (rp, sp) := if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp
        if sp == 0 then 0
        else
          (terms.map fun (vq, cq) =>
            if vq == vp then 0
            else
              let (rq, sq) := if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq
              if sq == 0 then 0
              else dirMat rp rq (-(sp * sq * cp * cq * hw)) r' c').sum).sum =
      (terms.map fun (vp, cp) =>
        (terms.map fun (vq, cq) =>
          let (rp, sp) := if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp
          let (rq, sq) := if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq
          if sp == 0 || sq == 0 || vq == vp then 0
          else dirMat rp rq (-(sp * sq * cp * cq * hw)) r' c').sum).sum := by
    intro r' c'
    congr 1; refine List.map_congr_left fun p _ => ?_
    rcases p with ⟨vp, cp⟩; dsimp only []
    by_cases hsp : ((if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp).2 == 0) = true
    · simp only [hsp, ↓reduceIte]
      symm; refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨⟨vq, cq⟩, _, rfl⟩
      dsimp only []
      simp only [Bool.true_or, ↓reduceIte]
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      congr 1; refine List.map_congr_left fun q _ => ?_
      rcases q with ⟨vq, cq⟩; dsimp only []
      by_cases hv : (vq == vp) = true
      · simp [hv]
      · simp only [hv, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hpush r c, hpush c r, list_sum_map_swap terms terms]
  congr 1; refine List.map_congr_left fun p _ => ?_
  congr 1; refine List.map_congr_left fun q _ => ?_
  rcases p with ⟨vp, cp⟩; rcases q with ⟨vq, cq⟩
  dsimp only []
  have heq_comm : (vp == vq) = (vq == vp) := by
    by_cases h1 : vp = vq <;> simp [h1, eq_comm]
  by_cases h1 : ((if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp).2 == 0) = true <;>
    by_cases h2 : ((if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq).2 == 0) = true <;>
    by_cases h3 : (vq == vp) = true
  all_goals simp only [h1, h2, h3, heq_comm, Bool.or_true, Bool.or_false, ↓reduceIte]
  unfold dirMat
  have hand : (r = (if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq).1 ∧
               c = (if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp).1) ↔
              (c = (if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp).1 ∧
               r = (if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq).1) := by tauto
  simp only [hand]
  split_ifs <;> ring

lemma evalOrbitMat_sym (isEven : Bool) (n h : ℕ) (n4 : ℤ) (orb : CutOrbit) (r c : ℕ) :
    evalOrbitMat isEven n h n4 orb r c = evalOrbitMat isEven n h n4 orb c r := by
  cases orb with
  | hyp isSelf sb bw terms wq =>
    unfold evalOrbitMat applyHypInstanceMat
    cases isSelf
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      · congr 1
        · exact hypPairMat_sym _ _ _ _ _ _ _
        · exact hypWbMat_sym _ _ _ _ _ _ _ _ _
      · congr 1
        · exact hypPairMat_sym _ _ _ _ _ _ _
        · exact hypWbMat_sym _ _ _ _ _ _ _ _ _
    · simp only [↓reduceIte]
      congr 1
      · exact hypPairMat_sym _ _ _ _ _ _ _
      · exact hypWbMat_sym _ _ _ _ _ _ _ _ _
  | bnd isSelf a b sgn wq =>
    unfold evalOrbitMat
    by_cases hc : (a == 0 && b == n && isSelf) = true
    · simp only [hc, ↓reduceIte]; exact subZPairMat_sym _ _ _ _ _ _ _ _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      apply congrArg₂ (· + ·) <;> exact subZPairMat_sym _ _ _ _ _ _ _ _
  | dbnd isSelf typ i sa sb wq =>
    unfold evalOrbitMat
    by_cases ht1 : (typ == 1) = true
    · simp only [ht1, ↓reduceIte]
      repeat (first | apply congrArg₂ (· + ·) | exact subRow0ZMat_sym _ _ _ _ _ _ _ | exact subRow1ZMat_sym _ _ _ _ _ _ _ | exact subZPairMat_sym _ _ _ _ _ _ _ _)
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
      by_cases ht3 : (typ == 3 && isSelf) = true
      · simp only [ht3, ↓reduceIte]
        repeat (first | apply congrArg₂ (· + ·) | exact subRow0ZMat_sym _ _ _ _ _ _ _ | exact subRow1ZMat_sym _ _ _ _ _ _ _ | exact subZPairMat_sym _ _ _ _ _ _ _ _)
      · simp only [ht3, Bool.false_eq_true, ↓reduceIte]
        apply congrArg₂ (· + ·) <;> exact subZPairMat_sym _ _ _ _ _ _ _ _

lemma evalAllOrbitsMat_sym (isEven : Bool) (n : ℕ) (batches : List (List (List CutOrbit))) (r c : ℕ) :
    evalAllOrbitsMat isEven n batches r c = evalAllOrbitsMat isEven n batches c r := by
  unfold evalAllOrbitsMat; dsimp only []
  congr 1; refine List.map_congr_left fun grp _ => ?_
  congr 1; refine List.map_congr_left fun sub _ => ?_
  congr 1; refine List.map_congr_left fun orb _ => ?_
  exact evalOrbitMat_sym _ _ _ _ _ _ _

lemma baseOddEntry_sym (sp : LeafSpec) (r c : ℕ) :
    baseOddEntry sp r c = baseOddEntry sp c r := by
  unfold baseOddEntry; dsimp only []
  by_cases hr0 : r = 0 <;> by_cases hc0 : c = 0
  · subst hr0; subst hc0; simp
  · subst hr0; simp [beq_eq_false_iff_ne.mpr hc0]
  · subst hc0; simp [beq_eq_false_iff_ne.mpr hr0]
  · simp only [beq_eq_false_iff_ne.mpr hr0, beq_eq_false_iff_ne.mpr hc0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have habs : absDiffNat (r - 1) (c - 1) = absDiffNat (c - 1) (r - 1) := by unfold absDiffNat; split_ifs <;> omega
    have hsub : sp.n - (r - 1) - (c - 1) = sp.n - (c - 1) - (r - 1) := by omega
    rw [habs, hsub]
    by_cases heq : r - 1 = c - 1
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
    · have heq' : c - 1 ≠ r - 1 := Ne.symm heq
      simp only [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr heq', Bool.false_eq_true, ↓reduceIte]; ring

lemma baseEvenEntry_sym (sp : LeafSpec) (r c : ℕ) :
    baseEvenEntry sp r c = baseEvenEntry sp c r := by
  unfold baseEvenEntry; dsimp only []
  by_cases hr0 : r = 0 <;> by_cases hc0 : c = 0
  · subst hr0; subst hc0; simp
  · subst hr0; simp [beq_eq_false_iff_ne.mpr hc0]
  · subst hc0; simp [beq_eq_false_iff_ne.mpr hr0]
  · simp only [beq_eq_false_iff_ne.mpr hr0, beq_eq_false_iff_ne.mpr hc0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hrh : r - 1 = sp.n / 2 <;> by_cases hch : c - 1 = sp.n / 2
    · simp [hrh, hch]
    · simp [hrh, beq_eq_false_iff_ne.mpr hch]
    · simp [hch, beq_eq_false_iff_ne.mpr hrh]
    · simp only [beq_eq_false_iff_ne.mpr hrh, beq_eq_false_iff_ne.mpr hch, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have habs : absDiffNat (r - 1) (c - 1) = absDiffNat (c - 1) (r - 1) := by unfold absDiffNat; split_ifs <;> omega
      have hsub : sp.n - (r - 1) - (c - 1) = sp.n - (c - 1) - (r - 1) := by omega
      rw [habs, hsub]
      by_cases heq : r - 1 = c - 1
      · simp only [heq, beq_self_eq_true, ↓reduceIte]
      · have heq' : c - 1 ≠ r - 1 := Ne.symm heq
        simp only [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr heq', Bool.false_eq_true, ↓reduceIte]; ring

private lemma evenRow_lt_256 {n a : ℕ} (hn : n ≤ 500) : evenRow n a < 256 := by
  unfold evenRow; split_ifs <;> omega

private lemma oddRowSign_fst_lt_256 {n h a : ℕ} (hn : n = 2 * h) (hnle : n ≤ 500) :
    (oddRowSign n h a).1 < 256 := by
  unfold oddRowSign; split_ifs <;> omega

private lemma wf_subZPairBand {isEven : Bool} {n h rLo rHi a b : ℕ} {delta : ℤ} {t : WordTree}
    (ht : WFWordTree 11 t) :
    WFWordTree 11 (subZPairBand isEven n h rLo rHi a b delta t) := by
  unfold subZPairBand; dsimp only []
  cases isEven
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact ht
    · exact wf_addBandSym ht
  · simp only [↓reduceIte]; exact wf_addBandSym ht

private lemma wf_subRow0ZBand {isEven : Bool} {n h rLo rHi a : ℕ} {delta : ℤ} {t : WordTree}
    (ht : WFWordTree 11 t) :
    WFWordTree 11 (subRow0ZBand isEven n h rLo rHi a delta t) := by
  unfold subRow0ZBand; dsimp only []
  cases isEven
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact ht
    · exact wf_addBandSym ht
  · simp only [↓reduceIte]; exact ht

private lemma wf_subRow1ZBand {isEven : Bool} {n h rLo rHi a : ℕ} {delta : ℤ} {t : WordTree}
    (ht : WFWordTree 11 t) :
    WFWordTree 11 (subRow1ZBand isEven n h rLo rHi a delta t) := by
  unfold subRow1ZBand
  cases isEven
  · simp only [Bool.not_false, ↓reduceIte]; exact ht
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact wf_addBandSym ht

private lemma getWordTree_subZPairBand {isEven : Bool} {n h rLo rHi a b r c : ℕ} {delta : ℤ} {t : WordTree}
    (hn : n = 2 * h) (hnle : n ≤ 500) (ht : WFWordTree 11 t)
    (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8) (hc : c < 256) :
    getWordTree 11 ((r - rLo) * 256 + c) (subZPairBand isEven n h rLo rHi a b delta t) =
      getWordTree 11 ((r - rLo) * 256 + c) t + subZPairMat isEven n h a b delta r c := by
  unfold subZPairBand subZPairMat
  cases isEven
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h0
    · ring
    · exact getWordTree_addBandSym ht hrLo hrHi hband hc
        (oddRowSign_fst_lt_256 hn hnle) (oddRowSign_fst_lt_256 hn hnle)
  · simp only [↓reduceIte]
    exact getWordTree_addBandSym ht hrLo hrHi hband hc (evenRow_lt_256 hnle) (evenRow_lt_256 hnle)

private lemma getWordTree_subRow0ZBand {isEven : Bool} {n h rLo rHi a r c : ℕ} {delta : ℤ} {t : WordTree}
    (hn : n = 2 * h) (hnle : n ≤ 500) (ht : WFWordTree 11 t)
    (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8) (hc : c < 256) :
    getWordTree 11 ((r - rLo) * 256 + c) (subRow0ZBand isEven n h rLo rHi a delta t) =
      getWordTree 11 ((r - rLo) * 256 + c) t + subRow0ZMat isEven n h a delta r c := by
  unfold subRow0ZBand subRow0ZMat
  cases isEven
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h0
    · ring
    · exact getWordTree_addBandSym ht hrLo hrHi hband hc (by omega) (oddRowSign_fst_lt_256 hn hnle)
  · simp

private lemma getWordTree_subRow1ZBand {isEven : Bool} {n h rLo rHi a r c : ℕ} {delta : ℤ} {t : WordTree}
    (hnle : n ≤ 500) (ht : WFWordTree 11 t)
    (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8) (hc : c < 256) :
    getWordTree 11 ((r - rLo) * 256 + c) (subRow1ZBand isEven n h rLo rHi a delta t) =
      getWordTree 11 ((r - rLo) * 256 + c) t + subRow1ZMat isEven n h a delta r c := by
  unfold subRow1ZBand subRow1ZMat
  cases isEven
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact getWordTree_addBandSym ht hrLo hrHi hband hc (by omega) (evenRow_lt_256 hnle)

private lemma wf_applyHypInstanceBand_inner (isEven : Bool) (n h rLo rHi : ℕ) (hw : ℤ)
    (vp : ℕ) (cp : ℤ) (rp : ℕ) (sp : ℤ) :
    ∀ (qs : List (ℕ × ℤ)) (a : WordTree), WFWordTree 11 a →
      WFWordTree 11 (applyHypInstanceBand.outer.inner isEven n h rLo rHi hw vp cp rp sp qs a)
  | [], _, ha => ha
  | (vq, cq) :: qs, a, ha => by
    unfold applyHypInstanceBand.outer.inner
    by_cases hv : (vq == vp) = true
    · simp only [hv, ↓reduceIte]
      exact wf_applyHypInstanceBand_inner isEven n h rLo rHi hw vp cp rp sp qs a ha
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hsq : ((if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq).2 == 0) = true
      · simp only [hsq, ↓reduceIte]
        exact wf_applyHypInstanceBand_inner isEven n h rLo rHi hw vp cp rp sp qs a ha
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
        exact wf_applyHypInstanceBand_inner isEven n h rLo rHi hw vp cp rp sp qs _ (wf_addBandDir ha)

private lemma wf_applyHypInstanceBand_outer (isEven : Bool) (n h rLo rHi : ℕ) (hw : ℤ)
    (allTerms : List (ℕ × ℤ)) :
    ∀ (xs : List (ℕ × ℤ)),
      WFWordTree 11 (applyHypInstanceBand.outer isEven n h rLo rHi hw allTerms xs)
  | [] => WFWordTree.zero 11
  | (vp, cp) :: rest => by
    unfold applyHypInstanceBand.outer
    by_cases hrib : (!rowInBand isEven n h rLo rHi vp) = true
    · simp only [hrib, ↓reduceIte]
      exact wf_applyHypInstanceBand_outer isEven n h rLo rHi hw allTerms rest
    · simp only [hrib, Bool.false_eq_true, ↓reduceIte]
      exact wf_mergeWordTree
        (wf_applyHypInstanceBand_inner isEven n h rLo rHi hw vp cp _ _ allTerms .zero (WFWordTree.zero 11))
        (wf_applyHypInstanceBand_outer isEven n h rLo rHi hw allTerms rest)

private lemma wf_applyHypInstanceBand_wbLoop (isEven : Bool) (n h rLo rHi : ℕ) (bw hw : ℤ) :
    ∀ (xs : List (ℕ × ℤ)) (acc : WordTree), WFWordTree 11 acc →
      WFWordTree 11 (applyHypInstanceBand.wbLoop isEven n h rLo rHi bw hw xs acc)
  | [], _, ha => ha
  | (v, c) :: rest, acc, ha => by
    unfold applyHypInstanceBand.wbLoop
    cases isEven
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : ((oddRowSign n h v).2 == 0) = true
      · simp only [h0, ↓reduceIte]
        exact wf_applyHypInstanceBand_wbLoop false n h rLo rHi bw hw rest acc ha
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact wf_applyHypInstanceBand_wbLoop false n h rLo rHi bw hw rest _ (wf_addBandSym ha)
    · simp only [↓reduceIte]
      exact wf_applyHypInstanceBand_wbLoop true n h rLo rHi bw hw rest _ (wf_addBandSym ha)

private lemma wf_applyHypInstanceBand (isEven : Bool) (n h rLo rHi : ℕ) (sb bw hw : ℤ)
    (hasTerm : Bool) (terms : List (ℕ × ℤ)) :
    WFWordTree 11 (applyHypInstanceBand isEven n h rLo rHi sb bw hw hasTerm terms) := by
  unfold applyHypInstanceBand
  have ht1 : WFWordTree 11 (if !hasTerm then .zero else applyHypInstanceBand.outer isEven n h rLo rHi hw terms terms) := by
    cases hasTerm
    · simp only [Bool.not_false, ↓reduceIte]; exact WFWordTree.zero 11
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact wf_applyHypInstanceBand_outer isEven n h rLo rHi hw terms terms
  by_cases hskip : (sb == 0 || (if isEven then sb == -1 else sb == 1)) = true
  · simp only [hskip, ↓reduceIte]; exact ht1
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    exact wf_mergeWordTree ht1 (wf_applyHypInstanceBand_wbLoop isEven n h rLo rHi bw hw terms .zero (WFWordTree.zero 11))

private lemma getWordTree_applyHypInstanceBand_inner (isEven : Bool) (n h rLo rHi r c : ℕ)
    (hn : n = 2 * h) (hnle : n ≤ 500) (hw : ℤ) (vp : ℕ) (cp : ℤ) (rp : ℕ) (sp : ℤ)
    (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8) (hc : c < 256) :
    ∀ (qs : List (ℕ × ℤ)) (a : WordTree), WFWordTree 11 a →
      getWordTree 11 ((r - rLo) * 256 + c) (applyHypInstanceBand.outer.inner isEven n h rLo rHi hw vp cp rp sp qs a) =
        getWordTree 11 ((r - rLo) * 256 + c) a +
          (qs.map fun (vq, cq) =>
            if vq == vp then 0
            else
              let (rq, sq) := if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq
              if sq == 0 then 0
              else dirMat rp rq (-(sp * sq * cp * cq * hw)) r c).sum
  | [], a, _ => by simp [applyHypInstanceBand.outer.inner]
  | (vq, cq) :: qs, a, ha => by
    unfold applyHypInstanceBand.outer.inner
    simp only [List.map_cons, List.sum_cons]
    by_cases hv : (vq == vp) = true
    · simp only [hv, ↓reduceIte]
      rw [getWordTree_applyHypInstanceBand_inner isEven n h rLo rHi r c hn hnle hw vp cp rp sp hrLo hrHi hband hc qs a ha]
      ring
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      set rq := (if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq).1
      set sq := (if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq).2
      by_cases hsq : (sq == 0) = true
      · simp only [hsq, ↓reduceIte]
        rw [getWordTree_applyHypInstanceBand_inner isEven n h rLo rHi r c hn hnle hw vp cp rp sp hrLo hrHi hband hc qs a ha]
        ring
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
        have hrq : rq < 256 := by
          dsimp [rq]; cases isEven
          · exact oddRowSign_fst_lt_256 hn hnle
          · exact evenRow_lt_256 hnle
        rw [getWordTree_applyHypInstanceBand_inner isEven n h rLo rHi r c hn hnle hw vp cp rp sp hrLo hrHi hband hc qs _ (wf_addBandDir ha),
            getWordTree_addBandDir ha hrLo hrHi hband hc hrq]
        ring

private lemma getWordTree_applyHypInstanceBand_outer (isEven : Bool) (n h rLo rHi r c : ℕ)
    (hn : n = 2 * h) (hnle : n ≤ 500) (hw : ℤ) (allTerms : List (ℕ × ℤ))
    (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8) (hc : c < 256) :
    ∀ (xs : List (ℕ × ℤ)),
      getWordTree 11 ((r - rLo) * 256 + c) (applyHypInstanceBand.outer isEven n h rLo rHi hw allTerms xs) =
        (xs.map fun (vp, cp) =>
          let (rp, sp) := if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp
          if sp == 0 then 0
          else
            (allTerms.map fun (vq, cq) =>
              if vq == vp then 0
              else
                let (rq, sq) := if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq
                if sq == 0 then 0
                else dirMat rp rq (-(sp * sq * cp * cq * hw)) r c).sum).sum
  | [] => by simp [applyHypInstanceBand.outer, getWordTree]
  | (vp, cp) :: rest => by
    unfold applyHypInstanceBand.outer
    simp only [List.map_cons, List.sum_cons]
    have ih := getWordTree_applyHypInstanceBand_outer isEven n h rLo rHi r c hn hnle hw allTerms hrLo hrHi hband hc rest
    by_cases hrib : rowInBand isEven n h rLo rHi vp = true
    · simp only [hrib, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hsp_ne : ((if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp).2 == 0) = false := by
        unfold rowInBand at hrib
        cases isEven <;> simp_all
      rw [getWordTree_mergeWordTree ((r - rLo) * 256 + c)
            (wf_applyHypInstanceBand_inner isEven n h rLo rHi hw vp cp _ _ allTerms .zero (WFWordTree.zero 11))
            (wf_applyHypInstanceBand_outer isEven n h rLo rHi hw allTerms rest),
          getWordTree_applyHypInstanceBand_inner isEven n h rLo rHi r c hn hnle hw vp cp _ _ hrLo hrHi hband hc allTerms .zero (WFWordTree.zero 11),
          ih]
      simp [hsp_ne, getWordTree]
    · simp only [hrib, Bool.not_false, ↓reduceIte, ih]
      -- If `!rowInBand`, then either `sp == 0` or `rp ≠ r`, so all `dirMat rp _ _ r c = 0`!
      set rp := (if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp).1
      set sp := (if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp).2
      by_cases hsp : (sp == 0) = true
      · simp [hsp]
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        have hrne : r ≠ rp := by
          intro heq
          apply hrib
          unfold rowInBand
          cases isEven
          · simp only [Bool.false_eq_true, ↓reduceIte] at rp sp hsp ⊢
            have hrp : r = (oddRowSign n h vp).1 := heq
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro h0; exact hsp (by simp [sp, h0])
            · rw [← hrp]; exact hrLo
            · rw [← hrp]; exact hrHi
          · simp only [↓reduceIte] at rp ⊢
            have hrp : r = evenRow n vp := heq
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by rw [← hrp]; exact hrLo, by rw [← hrp]; exact hrHi⟩
        have hzero : (allTerms.map fun (vq, cq) =>
            if vq == vp then 0
            else
              let (rq, sq) := if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq
              if sq == 0 then 0
              else dirMat rp rq (-(sp * sq * cp * cq * hw)) r c).sum = 0 := by
          refine List.sum_eq_zero fun x hx => ?_
          rcases List.mem_map.mp hx with ⟨⟨vq, cq⟩, _, rfl⟩
          dsimp only []
          split_ifs <;> simp [dirMat, hrne]
        rw [hzero, zero_add]

private lemma getWordTree_applyHypInstanceBand_wbLoop (isEven : Bool) (n h rLo rHi r c : ℕ)
    (hn : n = 2 * h) (hnle : n ≤ 500) (bw hw : ℤ)
    (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8) (hc : c < 256) :
    ∀ (xs : List (ℕ × ℤ)) (acc : WordTree), WFWordTree 11 acc →
      getWordTree 11 ((r - rLo) * 256 + c) (applyHypInstanceBand.wbLoop isEven n h rLo rHi bw hw xs acc) =
        getWordTree 11 ((r - rLo) * 256 + c) acc +
          (xs.map fun (v, cv) =>
            let sg := bw * cv
            if isEven then symMat 1 (evenRow n v) (-(2 * sg * hw)) r c
            else
              let (ov, sv) := oddRowSign n h v
              if sv == 0 then 0
              else symMat 1 ov (-(2 * sv * sg * hw)) r c).sum
  | [], acc, _ => by simp [applyHypInstanceBand.wbLoop]
  | (v, cv) :: rest, acc, ha => by
    unfold applyHypInstanceBand.wbLoop
    dsimp only []
    simp only [List.map_cons, List.sum_cons]
    cases isEven
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : ((oddRowSign n h v).2 == 0) = true
      · simp only [h0, ↓reduceIte]
        rw [getWordTree_applyHypInstanceBand_wbLoop false n h rLo rHi r c hn hnle bw hw hrLo hrHi hband hc rest acc ha]
        simp only [Bool.false_eq_true, ↓reduceIte]
        ring
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        rw [getWordTree_applyHypInstanceBand_wbLoop false n h rLo rHi r c hn hnle bw hw hrLo hrHi hband hc rest _ (wf_addBandSym ha),
            getWordTree_addBandSym ha hrLo hrHi hband hc (by omega) (oddRowSign_fst_lt_256 hn hnle)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        ring
    · simp only [↓reduceIte]
      rw [getWordTree_applyHypInstanceBand_wbLoop true n h rLo rHi r c hn hnle bw hw hrLo hrHi hband hc rest _ (wf_addBandSym ha),
          getWordTree_addBandSym ha hrLo hrHi hband hc (by omega) (evenRow_lt_256 hnle)]
      simp only [↓reduceIte]
      ring

private lemma anyTermInBand_false_imp (n rLo rHi : ℕ) :
    ∀ (terms : List (ℕ × ℤ)), anyTermInBand n rLo rHi terms = false →
      ∀ p ∈ terms, ¬(rLo ≤ evenRow n p.1 ∧ evenRow n p.1 < rHi)
  | [], _, _, hp => nomatch hp
  | (v, c) :: rest, h, p, hp => by
    unfold anyTermInBand at h
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    rcases List.mem_cons.mp hp with rfl | hmem
    · rintro ⟨h1, h2⟩; rcases h.1 with hn1 | hn2 <;> contradiction
    · exact anyTermInBand_false_imp n rLo rHi rest h.2 p hmem

private lemma hypPairMat_zero_of_no_term (isEven : Bool) (n h rLo rHi r c : ℕ)
    (hn : n = 2 * h) (hw : ℤ) (terms : List (ℕ × ℤ))
    (hrLo : rLo ≤ r) (hrHi : r < rHi)
    (hnone : ∀ p ∈ terms, ¬(rLo ≤ evenRow n p.1 ∧ evenRow n p.1 < rHi)) :
    hypPairMat isEven n h hw terms r c = 0 := by
  unfold hypPairMat
  refine List.sum_eq_zero fun x hx => ?_
  rcases List.mem_map.mp hx with ⟨⟨vp, cp⟩, hmem, rfl⟩
  dsimp only []
  by_cases hsp : ((if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp).2 == 0) = true
  · simp [hsp]
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    refine List.sum_eq_zero fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨⟨vq, cq⟩, _, rfl⟩
    dsimp only []
    by_cases hv : (vq == vp) = true
    · simp [hv]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hsq : ((if isEven then (evenRow n vq, (1 : ℤ)) else oddRowSign n h vq).2 == 0) = true
      · simp [hsq]
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
        have hrne : r ≠ (if isEven then (evenRow n vp, (1 : ℤ)) else oddRowSign n h vp).1 := by
          intro heq
          have hnot := hnone (vp, cp) hmem
          dsimp only at hnot
          cases isEven
          · simp only [Bool.false_eq_true, ↓reduceIte] at heq hsp
            unfold oddRowSign at heq hsp
            unfold evenRow at hnot
            split_ifs at heq hsp hnot <;> simp at hsp <;> omega
          · simp only [↓reduceIte] at heq
            exact hnot ⟨heq ▸ hrLo, heq ▸ hrHi⟩
        unfold dirMat; simp [hrne]

private lemma hypWbMat_zero_of_rLo_gt_1 (isEven : Bool) (n h rLo rHi r c : ℕ)
    (hn : n = 2 * h) (sb bw hw : ℤ) (terms : List (ℕ × ℤ))
    (hrLo : rLo ≤ r) (hrHi : r < rHi) (hgt : 1 < rLo)
    (hnone : ∀ p ∈ terms, ¬(rLo ≤ evenRow n p.1 ∧ evenRow n p.1 < rHi)) :
    hypWbMat isEven n h sb bw hw terms r c = 0 := by
  unfold hypWbMat
  by_cases hskip : (sb == 0 || (if isEven then sb == -1 else sb == 1)) = true
  · simp [hskip]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨⟨v, cv⟩, hmem, rfl⟩
    dsimp only []
    have hnot := hnone (v, cv) hmem
    dsimp only at hnot
    have hr1 : r ≠ 1 := by omega
    cases isEven
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : ((oddRowSign n h v).2 == 0) = true
      · simp [h0]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have hrov : r ≠ (oddRowSign n h v).1 := by
          intro heq; unfold oddRowSign at heq h0; unfold evenRow at hnot
          split_ifs at heq h0 hnot <;> omega
        unfold symMat dirMat; simp [hr1, hrov]
    · simp only [↓reduceIte]
      have hrev : r ≠ evenRow n v := by
        intro heq; exact hnot ⟨heq ▸ hrLo, heq ▸ hrHi⟩
      unfold symMat dirMat; simp [hr1, hrev]

private lemma hypWbMat_reverse_eq (isEven : Bool) (n h : ℕ) (hn : n = 2 * h)
    (sb bw hw : ℤ) (hsb : sb = 0 ∨ sb = 1 ∨ sb = -1)
    (terms : List (ℕ × ℤ)) (hbnd : ∀ p ∈ terms, p.1 ≤ n) (r c : ℕ) :
    let termsR := terms.reverse.map (fun (v, cv) => (n - v, cv))
    let bwR := if sb != 0 then sb * bw else 0
    hypWbMat isEven n h sb bwR hw termsR r c = hypWbMat isEven n h sb bw hw terms r c := by
  intro termsR bwR
  unfold hypWbMat
  by_cases hskip : (sb == 0 || (if isEven then sb == -1 else sb == 1)) = true
  · simp [hskip]
  simp only [hskip, Bool.false_eq_true, ↓reduceIte]
  have hsb_exact : (isEven = true ∧ sb = 1) ∨ (isEven = false ∧ sb = -1) := by
    cases isEven <;> rcases hsb with rfl | rfl | rfl <;> simp at hskip ⊢
  have hsum_rev : ∀ (f : ℕ × ℤ → ℤ),
      (termsR.map f).sum = (terms.map (fun p => f (n - p.1, p.2))).sum := by
    intro f
    dsimp only [termsR]
    rw [List.map_map, List.map_reverse, List.sum_reverse]
    rfl
  rw [hsum_rev]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rcases p with ⟨v, cv⟩
  have hv : v ≤ n := hbnd (v, cv) hp
  rcases hsb_exact with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hbwR : bwR = bw := by dsimp [bwR]; simp
    have hev : evenRow n (n - v) = evenRow n v := by
      unfold evenRow; split_ifs <;> omega
    simp [hbwR, hev]
  · have hbwR : bwR = -bw := by dsimp [bwR]; simp
    have hodd : (oddRowSign n h (n - v)).1 = (oddRowSign n h v).1 ∧
                (oddRowSign n h (n - v)).2 = -(oddRowSign n h v).2 := by
      constructor <;> (unfold oddRowSign; simp only [beq_iff_eq]; split_ifs <;> first | rfl | omega)
    simp only [Bool.false_eq_true, ↓reduceIte, hbwR, hodd.1, hodd.2]
    by_cases h0 : ((oddRowSign n h v).2 == 0) = true
    · have hv0 : (oddRowSign n h v).2 = 0 := beq_iff_eq.mp h0
      simp [hv0]
    · have hv0 : (oddRowSign n h v).2 ≠ 0 := by intro h'; exact h0 (beq_iff_eq.mpr h')
      have hneg0 : (-(oddRowSign n h v).2 == 0) = false := by simp [hv0]
      simp only [h0, hneg0, Bool.false_eq_true, ↓reduceIte]
      congr 1; ring

private lemma hypWbMat_mul2 (isEven : Bool) (n h : ℕ) (sb bw hw : ℤ) (terms : List (ℕ × ℤ)) (r c : ℕ) :
    hypWbMat isEven n h sb bw (2 * hw) terms r c = 2 * hypWbMat isEven n h sb bw hw terms r c := by
  unfold hypWbMat; dsimp only []
  by_cases hskip : (sb == 0 || (if isEven then sb == -1 else sb == 1)) = true
  · simp [hskip]
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    rw [← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun p _ => ?_
    rcases p with ⟨v, cv⟩; dsimp only []
    cases isEven
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · ring
      · unfold symMat dirMat; split_ifs <;> ring
    · simp only [↓reduceIte]
      unfold symMat dirMat; split_ifs <;> ring

private lemma wf_evalOrbitBand (isEven : Bool) (n h rLo rHi : ℕ) (n4 : ℤ) (orb : CutOrbit) :
    WFWordTree 11 (evalOrbitBand isEven n h rLo rHi n4 orb) := by
  cases orb with
  | hyp isSelf sb bw terms wq =>
    unfold evalOrbitBand; dsimp only []
    split_ifs
    all_goals first
      | exact WFWordTree.zero 11
      | exact wf_applyHypInstanceBand _ _ _ _ _ _ _ _ _ _
      | exact wf_mergeWordTree (wf_applyHypInstanceBand _ _ _ _ _ _ _ _ _ _)
          (wf_applyHypInstanceBand _ _ _ _ _ _ _ _ _ _)
  | bnd isSelf a b sgn wq =>
    unfold evalOrbitBand; dsimp only []
    split_ifs
    · exact WFWordTree.zero 11
    · exact wf_subZPairBand (WFWordTree.zero 11)
    · exact wf_subZPairBand (wf_subZPairBand (WFWordTree.zero 11))
  | dbnd isSelf typ i sa sb wq =>
    unfold evalOrbitBand; dsimp only []
    split_ifs
    · exact WFWordTree.zero 11
    · exact wf_subZPairBand (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand
        (wf_subZPairBand (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11))))))))
    · exact wf_subZPairBand (wf_subRow1ZBand (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11)))))
    · exact wf_subZPairBand (wf_subZPairBand (WFWordTree.zero 11))

private lemma getWordTree_evalOrbitBand (isEven : Bool) (n h rLo rHi r c : ℕ)
    (hn : n = 2 * h) (hnle : n ≤ 500) (n4 : ℤ) (orb : CutOrbit)
    (hok : (checkSingleOrbit n orb).1 = true)
    (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8) (hc : c < 256) :
    getWordTree 11 ((r - rLo) * 256 + c) (evalOrbitBand isEven n h rLo rHi n4 orb) =
      evalOrbitMat isEven n h n4 orb r c := by
  have happly : ∀ (sb bw hw : ℤ) (hasTerm : Bool) (terms : List (ℕ × ℤ)),
      (hasTerm = false → ∀ p ∈ terms, ¬(rLo ≤ evenRow n p.1 ∧ evenRow n p.1 < rHi)) →
      getWordTree 11 ((r - rLo) * 256 + c) (applyHypInstanceBand isEven n h rLo rHi sb bw hw hasTerm terms) =
        applyHypInstanceMat isEven n h sb bw hw terms r c := by
    intro sb bw hw hasTerm terms hno
    unfold applyHypInstanceBand applyHypInstanceMat
    have ht1_wf : WFWordTree 11 (if !hasTerm then .zero else applyHypInstanceBand.outer isEven n h rLo rHi hw terms terms) := by
      split_ifs
      · exact WFWordTree.zero 11
      · exact wf_applyHypInstanceBand_outer isEven n h rLo rHi hw terms terms
    have ht1_val : getWordTree 11 ((r - rLo) * 256 + c)
        (if !hasTerm then .zero else applyHypInstanceBand.outer isEven n h rLo rHi hw terms terms) =
        hypPairMat isEven n h hw terms r c := by
      cases hasTerm
      · simp only [Bool.not_false, ↓reduceIte, getWordTree]
        exact (hypPairMat_zero_of_no_term isEven n h rLo rHi r c hn hw terms hrLo hrHi (hno rfl)).symm
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact getWordTree_applyHypInstanceBand_outer isEven n h rLo rHi r c hn hnle hw terms hrLo hrHi hband hc terms
    by_cases hskip : (sb == 0 || (if isEven then sb == -1 else sb == 1)) = true
    · simp only [hskip, ↓reduceIte, ht1_val]
      unfold hypWbMat; simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      rw [getWordTree_mergeWordTree ((r - rLo) * 256 + c) ht1_wf
            (wf_applyHypInstanceBand_wbLoop isEven n h rLo rHi bw hw terms .zero (WFWordTree.zero 11)),
          ht1_val,
          getWordTree_applyHypInstanceBand_wbLoop isEven n h rLo rHi r c hn hnle bw hw hrLo hrHi hband hc terms .zero (WFWordTree.zero 11)]
      unfold hypWbMat; simp [hskip, getWordTree]
  cases orb with
  | hyp isSelf sb bw terms wq =>
    unfold checkSingleOrbit at hok
    have hsb_pm : sb = 0 ∨ sb = 1 ∨ sb = -1 := by
      by_cases h0 : sb = 0
      · exact Or.inl h0
      · by_cases h1 : sb = 1
        · exact Or.inr (Or.inl h1)
        · by_cases hm : sb = -1
          · exact Or.inr (Or.inr hm)
          · exfalso; simp [isPmOne, h0, h1, hm] at hok
    have hbnd : ∀ p ∈ terms, p.1 ≤ n := by
      have hinc : checkStrictlyInc 0 n terms = true := by
        by_contra hne
        have hfalse : checkStrictlyInc 0 n terms = false := Bool.eq_false_iff.mpr hne
        simp [hfalse] at hok
      intro p hp; exact le_of_lt (checkStrictlyInc_bounds 0 n terms hinc p hp).2
    have hrev_no : anyTermInBand n rLo rHi terms = false →
        ∀ p ∈ terms.reverse.map (fun (v, cv) => (n - v, cv)), ¬(rLo ≤ evenRow n p.1 ∧ evenRow n p.1 < rHi) := by
      intro hno p hp
      rcases List.mem_map.mp hp with ⟨⟨v, cv⟩, hmem, rfl⟩
      have hmem' := List.mem_reverse.mp hmem
      have hv : v ≤ n := hbnd (v, cv) hmem'
      have hev : evenRow n (n - v) = evenRow n v := by unfold evenRow; split_ifs <;> omega
      dsimp only []; rw [hev]
      exact anyTermInBand_false_imp n rLo rHi terms hno (v, cv) hmem'
    unfold evalOrbitBand evalOrbitMat; dsimp only []
    set hasTerm := anyTermInBand n rLo rHi terms
    set wbActive := (sb != 0 && (if isEven then sb == 1 else sb == -1))
    set hw : ℤ := 24 * n4 * Int.ofNat wq
    by_cases hzero : ((!wbActive || decide (rLo > 1)) && !hasTerm) = true
    · simp only [hzero, ↓reduceIte, getWordTree]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hzero
      have hno := anyTermInBand_false_imp n rLo rHi terms hzero.2
      have hnoR := hrev_no hzero.2
      have hp1 := hypPairMat_zero_of_no_term isEven n h rLo rHi r c hn hw terms hrLo hrHi hno
      have hp2 := hypPairMat_zero_of_no_term isEven n h rLo rHi r c hn hw (terms.reverse.map fun (v, cv) => (n - v, cv)) hrLo hrHi hnoR
      have hwb1 : hypWbMat isEven n h sb bw hw terms r c = 0 := by
        rcases hzero.1 with hwa | hgt
        · unfold hypWbMat
          have hskip : (sb == 0 || (if isEven then sb == -1 else sb == 1)) = true := by
            dsimp [wbActive] at hwa
            cases isEven <;> rcases hsb_pm with rfl | rfl | rfl <;> simp at hwa ⊢
          simp [hskip]
        · exact hypWbMat_zero_of_rLo_gt_1 isEven n h rLo rHi r c hn sb bw hw terms hrLo hrHi hgt hno
      have hwb2 : hypWbMat isEven n h sb (if sb != 0 then sb * bw else 0) hw
          (terms.reverse.map fun (v, cv) => (n - v, cv)) r c = 0 := by
        rw [hypWbMat_reverse_eq isEven n h hn sb bw hw hsb_pm terms hbnd r c, hwb1]
      unfold applyHypInstanceMat
      cases isSelf
      · simp only [Bool.false_eq_true, ↓reduceIte, hp1, hp2, hwb1, hwb2, add_zero]
      · simp only [↓reduceIte, hp1, hwb1, add_zero]
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      by_cases hfast : (!hasTerm && !isSelf) = true
      · simp only [hfast, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfast
        have hno := anyTermInBand_false_imp n rLo rHi terms hfast.1
        have hnoR := hrev_no hfast.1
        rw [happly sb bw (2 * hw) false terms (fun _ => hno)]
        simp only [hfast.2, Bool.false_eq_true, ↓reduceIte]
        unfold applyHypInstanceMat
        rw [hypPairMat_zero_of_no_term isEven n h rLo rHi r c hn (2 * hw) terms hrLo hrHi hno,
            hypPairMat_zero_of_no_term isEven n h rLo rHi r c hn hw terms hrLo hrHi hno,
            hypPairMat_zero_of_no_term isEven n h rLo rHi r c hn hw (terms.reverse.map fun (v, cv) => (n - v, cv)) hrLo hrHi hnoR,
            hypWbMat_reverse_eq isEven n h hn sb bw hw hsb_pm terms hbnd r c,
            hypWbMat_mul2]
        ring
      · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
        have h1 := happly sb bw hw hasTerm terms (anyTermInBand_false_imp n rLo rHi terms)
        by_cases hs : isSelf = true
        · simp only [hs, ↓reduceIte]; exact h1
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          rw [getWordTree_mergeWordTree ((r - rLo) * 256 + c)
                (wf_applyHypInstanceBand _ _ _ _ _ _ _ _ _ _)
                (wf_applyHypInstanceBand _ _ _ _ _ _ _ _ _ _),
              h1, happly sb (if sb != 0 then sb * bw else 0) hw hasTerm _ hrev_no]
  | bnd isSelf a b sgn wq =>
    unfold evalOrbitBand evalOrbitMat; dsimp only []
    by_cases hskip : (decide (rLo > 1) && !(decide (rLo ≤ evenRow n b) && decide (evenRow n b < rHi))) = true
    · simp only [hskip, ↓reduceIte, getWordTree]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hskip
      have hr1 : r ≠ 1 := by omega
      have hrevb : r ≠ evenRow n b := by
        intro heq; rcases hskip.2 with h1 | h2 <;> [exact h1 (heq ▸ hrLo); exact h2 (heq ▸ hrHi)]
      have hnb : b ≤ n := by
        unfold checkSingleOrbit at hok
        by_contra hgt
        have h1 : (b == n) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h2 : ¬(b < n) := by omega
        simp [h1, h2] at hok
      have hev_nb : evenRow n (n - b) = evenRow n b := by unfold evenRow; split_ifs <;> omega
      have hsz0 : ∀ (x y : ℕ) (d : ℤ), (x = 0 ∨ x = n ∨ x = b ∨ x = n - b) → (y = 0 ∨ y = n ∨ y = b ∨ y = n - b) →
          subZPairMat isEven n h x y d r c = 0 := by
        intro x y d hx hy
        have hrx : r ≠ evenRow n x ∧ (oddRowSign n h x).1 ≠ r := by
          rcases hx with rfl | rfl | rfl | rfl
          · constructor <;> [unfold evenRow; unfold oddRowSign] <;> split_ifs <;> omega
          · constructor <;> [unfold evenRow; unfold oddRowSign] <;> split_ifs <;> omega
          · refine ⟨hrevb, ?_⟩
            intro heq; unfold oddRowSign at heq; unfold evenRow at hrevb; split_ifs at heq hrevb <;> omega
          · refine ⟨by rw [hev_nb]; exact hrevb, ?_⟩
            intro heq; unfold oddRowSign at heq; unfold evenRow at hrevb; split_ifs at heq hrevb <;> omega
        have hry : r ≠ evenRow n y ∧ (oddRowSign n h y).1 ≠ r := by
          rcases hy with rfl | rfl | rfl | rfl
          · constructor <;> [unfold evenRow; unfold oddRowSign] <;> split_ifs <;> omega
          · constructor <;> [unfold evenRow; unfold oddRowSign] <;> split_ifs <;> omega
          · refine ⟨hrevb, ?_⟩
            intro heq; unfold oddRowSign at heq; unfold evenRow at hrevb; split_ifs at heq hrevb <;> omega
          · refine ⟨by rw [hev_nb]; exact hrevb, ?_⟩
            intro heq; unfold oddRowSign at heq; unfold evenRow at hrevb; split_ifs at heq hrevb <;> omega
        unfold subZPairMat; cases isEven
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · rfl
          · simp [symMat, dirMat, Ne.symm hrx.2, Ne.symm hry.2]
        · simp [symMat, dirMat, hrx.1, hry.1]
      split_ifs
      · exact (hsz0 0 n _ (Or.inl rfl) (Or.inr (Or.inl rfl))).symm
      · rw [hsz0 0 b _ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))),
            hsz0 (n - b) n _ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inl rfl))]; ring
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · rw [getWordTree_subZPairBand hn hnle (WFWordTree.zero 11) hrLo hrHi hband hc]; simp [getWordTree]
      · rw [getWordTree_subZPairBand hn hnle (wf_subZPairBand (WFWordTree.zero 11)) hrLo hrHi hband hc,
            getWordTree_subZPairBand hn hnle (WFWordTree.zero 11) hrLo hrHi hband hc]; simp [getWordTree]
  | dbnd isSelf typ i sa sb wq =>
    unfold evalOrbitBand evalOrbitMat; dsimp only []
    by_cases hskip : (decide (rLo > 1) && !(typ == 1 && decide (rLo ≤ evenRow n i) && decide (evenRow n i < rHi))) = true
    · simp only [hskip, ↓reduceIte, getWordTree]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hskip
      have hr0 : r ≠ 0 := by omega
      have hr1 : r ≠ 1 := by omega
      have h0n_zero : ∀ (x : ℕ), (x = 0 ∨ x = n) →
          (r ≠ evenRow n x ∧ (oddRowSign n h x).1 ≠ r) := by
        intro x hx; rcases hx with rfl | rfl
        · constructor <;> [unfold evenRow; unfold oddRowSign] <;> split_ifs <;> omega
        · constructor <;> [unfold evenRow; unfold oddRowSign] <;> split_ifs <;> omega
      have hr0z : ∀ (x : ℕ) (d : ℤ), (oddRowSign n h x).1 ≠ r → subRow0ZMat isEven n h x d r c = 0 := by
        intro x d hx; unfold subRow0ZMat; cases isEven
        · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
          · rfl
          · simp [symMat, dirMat, hr0, Ne.symm hx]
        · simp
      have hr1z : ∀ (x : ℕ) (d : ℤ), r ≠ evenRow n x → subRow1ZMat isEven n h x d r c = 0 := by
        intro x d hx; unfold subRow1ZMat; cases isEven
        · simp
        · simp [symMat, dirMat, hr0, hx]
      have hsz : ∀ (x y : ℕ) (d : ℤ),
          (r ≠ evenRow n x ∧ (oddRowSign n h x).1 ≠ r) →
          (r ≠ evenRow n y ∧ (oddRowSign n h y).1 ≠ r) →
          subZPairMat isEven n h x y d r c = 0 := by
        intro x y d hx hy; unfold subZPairMat; cases isEven
        · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
          · rfl
          · simp [symMat, dirMat, Ne.symm hx.2, Ne.symm hy.2]
        · simp [symMat, dirMat, hx.1, hy.1]
      by_cases ht1 : (typ == 1) = true
      · simp only [ht1, ↓reduceIte]
        have hi_le : i ≤ n := by
          unfold checkSingleOrbit at hok
          have hty1 : typ = 1 := beq_iff_eq.mp ht1
          subst hty1
          by_contra hgt
          have h2 : ¬(i < n) := by omega
          simp [h2] at hok
        have hrevi : r ≠ evenRow n i := by
          intro heq
          rcases hskip.2 with h1 | h2
          · rcases h1 with h1a | h1b
            · simp [ht1] at h1a
            · exact h1b (heq ▸ hrLo)
          · exact h2 (heq ▸ hrHi)
        have hni : r ≠ evenRow n i ∧ (oddRowSign n h i).1 ≠ r := by
          refine ⟨hrevi, ?_⟩
          intro heq; unfold oddRowSign at heq; unfold evenRow at hrevi; split_ifs at heq hrevi <;> omega
        have hev_ni : evenRow n (n - i) = evenRow n i := by unfold evenRow; split_ifs <;> omega
        have hnni : r ≠ evenRow n (n - i) ∧ (oddRowSign n h (n - i)).1 ≠ r := by
          refine ⟨by rw [hev_ni]; exact hrevi, ?_⟩
          intro heq; unfold oddRowSign at heq; unfold evenRow at hrevi; split_ifs at heq hrevi <;> omega
        rw [hr0z 0 _ (h0n_zero 0 (Or.inl rfl)).2, hr0z i _ hni.2, hr1z i _ hni.1,
            hsz 0 i _ (h0n_zero 0 (Or.inl rfl)) hni,
            hr0z n _ (h0n_zero n (Or.inr rfl)).2, hr0z (n - i) _ hnni.2, hr1z (n - i) _ hnni.1,
            hsz n (n - i) _ (h0n_zero n (Or.inr rfl)) hnni]
        ring
      · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
        by_cases ht3 : (typ == 3 && isSelf) = true
        · simp only [ht3, ↓reduceIte]
          rw [hr0z 0 _ (h0n_zero 0 (Or.inl rfl)).2, hr0z n _ (h0n_zero n (Or.inr rfl)).2,
              hr1z 0 _ (h0n_zero 0 (Or.inl rfl)).1, hr1z n _ (h0n_zero n (Or.inr rfl)).1,
              hsz 0 n _ (h0n_zero 0 (Or.inl rfl)) (h0n_zero n (Or.inr rfl))]
          ring
        · simp only [ht3, Bool.false_eq_true, ↓reduceIte]
          rw [hsz 0 n _ (h0n_zero 0 (Or.inl rfl)) (h0n_zero n (Or.inr rfl))]; ring
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      by_cases ht1 : (typ == 1) = true
      · simp only [ht1, ↓reduceIte]
        rw [getWordTree_subZPairBand hn hnle (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (wf_subZPairBand (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11)))))))) hrLo hrHi hband hc,
            getWordTree_subRow1ZBand hnle (wf_subRow0ZBand (wf_subRow0ZBand (wf_subZPairBand (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11))))))) hrLo hrHi hband hc,
            getWordTree_subRow0ZBand hn hnle (wf_subRow0ZBand (wf_subZPairBand (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11)))))) hrLo hrHi hband hc,
            getWordTree_subRow0ZBand hn hnle (wf_subZPairBand (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11))))) hrLo hrHi hband hc,
            getWordTree_subZPairBand hn hnle (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11)))) hrLo hrHi hband hc,
            getWordTree_subRow1ZBand hnle (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11))) hrLo hrHi hband hc,
            getWordTree_subRow0ZBand hn hnle (wf_subRow0ZBand (WFWordTree.zero 11)) hrLo hrHi hband hc,
            getWordTree_subRow0ZBand hn hnle (WFWordTree.zero 11) hrLo hrHi hband hc, getWordTree_zero]
        ring
      · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
        by_cases ht3 : (typ == 3 && isSelf) = true
        · simp only [ht3, ↓reduceIte]
          rw [getWordTree_subZPairBand hn hnle (wf_subRow1ZBand (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11))))) hrLo hrHi hband hc,
              getWordTree_subRow1ZBand hnle (wf_subRow1ZBand (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11)))) hrLo hrHi hband hc,
              getWordTree_subRow1ZBand hnle (wf_subRow0ZBand (wf_subRow0ZBand (WFWordTree.zero 11))) hrLo hrHi hband hc,
              getWordTree_subRow0ZBand hn hnle (wf_subRow0ZBand (WFWordTree.zero 11)) hrLo hrHi hband hc,
              getWordTree_subRow0ZBand hn hnle (WFWordTree.zero 11) hrLo hrHi hband hc, getWordTree_zero]
          ring
        · simp only [ht3, Bool.false_eq_true, ↓reduceIte]
          rw [getWordTree_subZPairBand hn hnle (wf_subZPairBand (WFWordTree.zero 11)) hrLo hrHi hband hc,
              getWordTree_subZPairBand hn hnle (WFWordTree.zero 11) hrLo hrHi hband hc, getWordTree_zero]
          ring

private lemma pairMergeTree_length (xs : List WordTree) :
    (pairMergeTree xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => rfl
  | [_] => simp [pairMergeTree]
  | _ :: _ :: rest =>
    simp only [pairMergeTree, List.length_cons, pairMergeTree_length rest]; omega

private lemma wf_pairMergeTree (k : ℕ) : ∀ (xs : List WordTree),
    (∀ t ∈ xs, WFWordTree k t) → ∀ t ∈ pairMergeTree xs, WFWordTree k t
  | [], _, _, h => nomatch h
  | [t], hwf, t', ht' => by
    simp only [pairMergeTree, List.mem_singleton] at ht'
    rw [ht']; exact hwf t (by simp)
  | t1 :: t2 :: rest, hwf, t', ht' => by
    simp only [pairMergeTree, List.mem_cons] at ht'
    rcases ht' with rfl | hmem
    · exact wf_mergeWordTree (hwf t1 (by simp)) (hwf t2 (by simp))
    · exact wf_pairMergeTree k rest (fun t ht => hwf t (by simp [ht])) t' hmem

private lemma getWordTree_pairMergeTree (k idx : ℕ) : ∀ (xs : List WordTree),
    (∀ t ∈ xs, WFWordTree k t) →
    ((pairMergeTree xs).map (getWordTree k idx)).sum = (xs.map (getWordTree k idx)).sum
  | [], _ => rfl
  | [_], _ => rfl
  | t1 :: t2 :: rest, hwf => by
    simp only [pairMergeTree, List.map_cons, List.sum_cons,
      getWordTree_mergeWordTree idx (hwf t1 (by simp)) (hwf t2 (by simp)),
      getWordTree_pairMergeTree k idx rest (fun t ht => hwf t (by simp [ht]))]
    ring

lemma wf_reduceTree16 (k : ℕ) (xs : List WordTree) (hwf : ∀ t ∈ xs, WFWordTree k t) :
    WFWordTree k (reduceTree16 xs) := by
  unfold reduceTree16
  have h1 := wf_pairMergeTree k xs hwf
  have h2 := wf_pairMergeTree k _ h1
  have h3 := wf_pairMergeTree k _ h2
  have h4 := wf_pairMergeTree k _ h3
  match hm : pairMergeTree (pairMergeTree (pairMergeTree (pairMergeTree xs))) with
  | [] => exact WFWordTree.zero k
  | t :: _ => exact h4 t (by rw [hm]; simp)

private lemma wf_reduceTree32 (k : ℕ) (xs : List WordTree) (hwf : ∀ t ∈ xs, WFWordTree k t) :
    WFWordTree k (reduceTree32 xs) := by
  unfold reduceTree32
  have h1 := wf_pairMergeTree k xs hwf
  have h2 := wf_pairMergeTree k _ h1
  have h3 := wf_pairMergeTree k _ h2
  have h4 := wf_pairMergeTree k _ h3
  have h5 := wf_pairMergeTree k _ h4
  match hm : pairMergeTree (pairMergeTree (pairMergeTree (pairMergeTree (pairMergeTree xs)))) with
  | [] => exact WFWordTree.zero k
  | t :: _ => exact h5 t (by rw [hm]; simp)

lemma getWordTree_reduceTree16 (k idx : ℕ) (xs : List WordTree)
    (hlen : xs.length ≤ 16) (hwf : ∀ t ∈ xs, WFWordTree k t) :
    getWordTree k idx (reduceTree16 xs) = (xs.map (getWordTree k idx)).sum := by
  unfold reduceTree16
  set l1 := pairMergeTree xs
  set l2 := pairMergeTree l1
  set l3 := pairMergeTree l2
  set l4 := pairMergeTree l3
  have hwf1 := wf_pairMergeTree k xs hwf
  have hwf2 := wf_pairMergeTree k l1 hwf1
  have hwf3 := wf_pairMergeTree k l2 hwf2
  have hl : l4.length ≤ 1 := by
    have h1 : l1.length = (xs.length + 1) / 2 := pairMergeTree_length xs
    have h2 : l2.length = (l1.length + 1) / 2 := pairMergeTree_length l1
    have h3 : l3.length = (l2.length + 1) / 2 := pairMergeTree_length l2
    have h4 : l4.length = (l3.length + 1) / 2 := pairMergeTree_length l3
    omega
  have hsum : (l4.map (getWordTree k idx)).sum = (xs.map (getWordTree k idx)).sum := by
    rw [getWordTree_pairMergeTree k idx l3 hwf3, getWordTree_pairMergeTree k idx l2 hwf2,
        getWordTree_pairMergeTree k idx l1 hwf1, getWordTree_pairMergeTree k idx xs hwf]
  match l4 with
  | [] => simpa [getWordTree_zero] using hsum
  | [t] => simpa using hsum
  | _ :: _ :: _ => simp at hl

private lemma getWordTree_reduceTree32 (k idx : ℕ) (xs : List WordTree)
    (hlen : xs.length ≤ 32) (hwf : ∀ t ∈ xs, WFWordTree k t) :
    getWordTree k idx (reduceTree32 xs) = (xs.map (getWordTree k idx)).sum := by
  unfold reduceTree32
  set l1 := pairMergeTree xs
  set l2 := pairMergeTree l1
  set l3 := pairMergeTree l2
  set l4 := pairMergeTree l3
  set l5 := pairMergeTree l4
  have hwf1 := wf_pairMergeTree k xs hwf
  have hwf2 := wf_pairMergeTree k l1 hwf1
  have hwf3 := wf_pairMergeTree k l2 hwf2
  have hwf4 := wf_pairMergeTree k l3 hwf3
  have hl : l5.length ≤ 1 := by
    have h1 : l1.length = (xs.length + 1) / 2 := pairMergeTree_length xs
    have h2 : l2.length = (l1.length + 1) / 2 := pairMergeTree_length l1
    have h3 : l3.length = (l2.length + 1) / 2 := pairMergeTree_length l2
    have h4 : l4.length = (l3.length + 1) / 2 := pairMergeTree_length l3
    have h5 : l5.length = (l4.length + 1) / 2 := pairMergeTree_length l4
    omega
  have hsum : (l5.map (getWordTree k idx)).sum = (xs.map (getWordTree k idx)).sum := by
    rw [getWordTree_pairMergeTree k idx l4 hwf4, getWordTree_pairMergeTree k idx l3 hwf3,
        getWordTree_pairMergeTree k idx l2 hwf2, getWordTree_pairMergeTree k idx l1 hwf1,
        getWordTree_pairMergeTree k idx xs hwf]
  match l5 with
  | [] => simpa [getWordTree_zero] using hsum
  | [t] => simpa using hsum
  | _ :: _ :: _ => simp at hl

/-- Batch shape predicate matching `reduceTree32` / `reduceTree16` / `reduceCost32` / `reduceCost16`. -/
def BatchesBounded (batches : List (List (List CutOrbit))) : Prop :=
  batches.length ≤ 32 ∧
  ∀ grp ∈ batches, grp.length ≤ 16 ∧ ∀ sub ∈ grp, sub.length ≤ 16

lemma wf_evalAllOrbitsBand (isEven : Bool) (n rLo rHi : ℕ) (batches : List (List (List CutOrbit))) :
    WFWordTree 11 (evalAllOrbitsBand isEven n rLo rHi batches) := by
  unfold evalAllOrbitsBand
  refine wf_reduceTree32 11 _ fun t ht => ?_
  rcases List.mem_map.mp ht with ⟨grp, _, rfl⟩
  refine wf_reduceTree16 11 _ fun t' ht' => ?_
  rcases List.mem_map.mp ht' with ⟨sub, _, rfl⟩
  refine wf_reduceTree16 11 _ fun t'' ht'' => ?_
  rcases List.mem_map.mp ht'' with ⟨orb, _, rfl⟩
  exact wf_evalOrbitBand _ _ _ _ _ _ _

lemma getWordTree_evalAllOrbitsBand (isEven : Bool) (n h rLo rHi r c : ℕ)
    (hn : n = 2 * h) (hnle : n ≤ 500)
    (batches : List (List (List CutOrbit))) (hbd : BatchesBounded batches)
    (hok : ∀ grp ∈ batches, ∀ sub ∈ grp, ∀ orb ∈ sub, (checkSingleOrbit n orb).1 = true)
    (hrLo : rLo ≤ r) (hrHi : r < rHi) (hband : rHi ≤ rLo + 8) (hc : c < 256) :
    getWordTree 11 ((r - rLo) * 256 + c) (evalAllOrbitsBand isEven n rLo rHi batches) =
      evalAllOrbitsMat isEven n batches r c := by
  unfold evalAllOrbitsBand evalAllOrbitsMat
  have hh : n / 2 = h := by omega
  rw [getWordTree_reduceTree32 11 _ _ (by simp [hbd.1])]
  · rw [List.map_map]
    congr 1; refine List.map_congr_left fun grp hgrp => ?_
    have hgrp_bd := hbd.2 grp hgrp
    dsimp only [Function.comp_apply]
    rw [getWordTree_reduceTree16 11 _ _ (by simp [hgrp_bd.1])]
    · rw [List.map_map]
      congr 1; refine List.map_congr_left fun sub hsub => ?_
      have hsub_bd := hgrp_bd.2 sub hsub
      dsimp only [Function.comp_apply]
      rw [getWordTree_reduceTree16 11 _ _ (by simp [hsub_bd])]
      · rw [List.map_map]
        congr 1; refine List.map_congr_left fun orb horb => ?_
        dsimp only [Function.comp_apply]
        rw [hh]
        exact getWordTree_evalOrbitBand isEven n h rLo rHi r c hn hnle (Int.ofNat (n ^ 4)) orb
          (hok grp hgrp sub hsub orb horb) hrLo hrHi hband hc
      · intro t ht; rcases List.mem_map.mp ht with ⟨orb, _, rfl⟩; exact wf_evalOrbitBand _ _ _ _ _ _ _
    · intro t ht; rcases List.mem_map.mp ht with ⟨sub, _, rfl⟩
      exact wf_reduceTree16 11 _ fun t' ht' => by
        rcases List.mem_map.mp ht' with ⟨orb, _, rfl⟩; exact wf_evalOrbitBand _ _ _ _ _ _ _
  · intro t ht; rcases List.mem_map.mp ht with ⟨grp, _, rfl⟩
    exact wf_reduceTree16 11 _ fun t' ht' => by
      rcases List.mem_map.mp ht' with ⟨sub, _, rfl⟩
      exact wf_reduceTree16 11 _ fun t'' ht'' => by
        rcases List.mem_map.mp ht'' with ⟨orb, _, rfl⟩; exact wf_evalOrbitBand _ _ _ _ _ _ _

private lemma pairCombineCost_length (xs : List (Bool × ℕ)) :
    (pairCombineCost xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => rfl
  | [_] => simp [pairCombineCost]
  | _ :: _ :: rest =>
    simp only [pairCombineCost, List.length_cons, pairCombineCost_length rest]; omega

private lemma pairCombineCost_all_sum (xs : List (Bool × ℕ)) :
    ((pairCombineCost xs).all Prod.fst = xs.all Prod.fst) ∧
    ((pairCombineCost xs).map Prod.snd).sum = (xs.map Prod.snd).sum := by
  match xs with
  | [] => simp [pairCombineCost]
  | [p] => simp [pairCombineCost]
  | (o1, c1) :: (o2, c2) :: rest =>
    have ih := pairCombineCost_all_sum rest
    simp only [pairCombineCost, List.all_cons, List.map_cons, List.sum_cons, ih.1, ih.2]
    exact ⟨by cases o1 <;> cases o2 <;> simp, by omega⟩

private lemma reduceCost16_sound (xs : List (Bool × ℕ)) (hlen : xs.length ≤ 16) :
    (reduceCost16 xs).1 = xs.all Prod.fst ∧
    (reduceCost16 xs).2 = (xs.map Prod.snd).sum := by
  unfold reduceCost16
  set l1 := pairCombineCost xs
  set l2 := pairCombineCost l1
  set l3 := pairCombineCost l2
  set l4 := pairCombineCost l3
  have hl : l4.length ≤ 1 := by
    have h1 : l1.length = (xs.length + 1) / 2 := pairCombineCost_length xs
    have h2 : l2.length = (l1.length + 1) / 2 := pairCombineCost_length l1
    have h3 : l3.length = (l2.length + 1) / 2 := pairCombineCost_length l2
    have h4 : l4.length = (l3.length + 1) / 2 := pairCombineCost_length l3
    omega
  have h1 := pairCombineCost_all_sum xs
  have h2 := pairCombineCost_all_sum l1
  have h3 := pairCombineCost_all_sum l2
  have h4 := pairCombineCost_all_sum l3
  have hall_eq : l4.all Prod.fst = xs.all Prod.fst := h4.1.trans (h3.1.trans (h2.1.trans h1.1))
  have hsum_eq : (l4.map Prod.snd).sum = (xs.map Prod.snd).sum := h4.2.trans (h3.2.trans (h2.2.trans h1.2))
  match l4 with
  | [] => exact ⟨by simpa using hall_eq, by simpa using hsum_eq⟩
  | [r] => exact ⟨by simpa using hall_eq, by simpa using hsum_eq⟩
  | _ :: _ :: _ => simp at hl

private lemma reduceCost32_sound (xs : List (Bool × ℕ)) (hlen : xs.length ≤ 32) :
    (reduceCost32 xs).1 = xs.all Prod.fst ∧
    (reduceCost32 xs).2 = (xs.map Prod.snd).sum := by
  unfold reduceCost32
  set l1 := pairCombineCost xs
  set l2 := pairCombineCost l1
  set l3 := pairCombineCost l2
  set l4 := pairCombineCost l3
  set l5 := pairCombineCost l4
  have hl : l5.length ≤ 1 := by
    have h1 : l1.length = (xs.length + 1) / 2 := pairCombineCost_length xs
    have h2 : l2.length = (l1.length + 1) / 2 := pairCombineCost_length l1
    have h3 : l3.length = (l2.length + 1) / 2 := pairCombineCost_length l2
    have h4 : l4.length = (l3.length + 1) / 2 := pairCombineCost_length l3
    have h5 : l5.length = (l4.length + 1) / 2 := pairCombineCost_length l4
    omega
  have h1 := pairCombineCost_all_sum xs
  have h2 := pairCombineCost_all_sum l1
  have h3 := pairCombineCost_all_sum l2
  have h4 := pairCombineCost_all_sum l3
  have h5 := pairCombineCost_all_sum l4
  have hall_eq : l5.all Prod.fst = xs.all Prod.fst := h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1)))
  have hsum_eq : (l5.map Prod.snd).sum = (xs.map Prod.snd).sum := h5.2.trans (h4.2.trans (h3.2.trans (h2.2.trans h1.2)))
  match l5 with
  | [] => exact ⟨by simpa using hall_eq, by simpa using hsum_eq⟩
  | [r] => exact ⟨by simpa using hall_eq, by simpa using hsum_eq⟩
  | _ :: _ :: _ => simp at hl

lemma checkAllOrbits_sound (n : ℕ) (batches : List (List (List CutOrbit)))
    (hbd : BatchesBounded batches) (cost6 : ℕ)
    (hok : checkAllOrbits n batches = (true, cost6)) :
    (∀ grp ∈ batches, ∀ sub ∈ grp, ∀ orb ∈ sub, (checkSingleOrbit n orb).1 = true) ∧
    cost6 = (batches.map fun grp =>
      (grp.map fun sub => (sub.map fun orb => (checkSingleOrbit n orb).2).sum).sum).sum := by
  have h1 := reduceCost32_sound (batches.map (checkOrbitBatch n)) (by simp [hbd.1])
  unfold checkAllOrbits at hok
  rw [hok] at h1
  dsimp only at h1
  constructor
  · intro grp hgrp sub hsub orb horb
    have hgrp_ok : (checkOrbitBatch n grp).1 = true := by
      have hall := List.all_eq_true.mp h1.1.symm
      exact hall (checkOrbitBatch n grp) (List.mem_map.mpr ⟨grp, hgrp, rfl⟩)
    have hgrp_bd := hbd.2 grp hgrp
    have h2 := reduceCost16_sound (grp.map fun s => reduceCost16 (s.map (checkSingleOrbit n))) (by simp [hgrp_bd.1])
    unfold checkOrbitBatch at hgrp_ok
    rw [hgrp_ok] at h2
    have hsub_ok : (reduceCost16 (sub.map (checkSingleOrbit n))).1 = true := by
      have hall := List.all_eq_true.mp h2.1.symm
      exact hall (reduceCost16 (sub.map (checkSingleOrbit n))) (List.mem_map.mpr ⟨sub, hsub, rfl⟩)
    have h3 := reduceCost16_sound (sub.map (checkSingleOrbit n)) (by simp [hgrp_bd.2 sub hsub])
    rw [hsub_ok] at h3
    have hall := List.all_eq_true.mp h3.1.symm
    exact hall (checkSingleOrbit n orb) (List.mem_map.mpr ⟨orb, horb, rfl⟩)
  · rw [h1.2, List.map_map]
    congr 1; refine List.map_congr_left fun grp hgrp => ?_
    have hgrp_bd := hbd.2 grp hgrp
    dsimp only [Function.comp_apply, checkOrbitBatch]
    rw [(reduceCost16_sound _ (by simp [hgrp_bd.1])).2, List.map_map]
    congr 1; refine List.map_congr_left fun sub hsub => ?_
    dsimp only [Function.comp_apply]
    rw [(reduceCost16_sound _ (by simp [hgrp_bd.2 sub hsub])).2, List.map_map]
    rfl

/-! ### 8b. Quarter-Split Row-1 & Band-8 Certificate Soundness -/

lemma evalAllOrbitsMat_append (isEven : Bool) (n : ℕ)
    (b1 b2 : List (List (List CutOrbit))) (r c : ℕ) :
    evalAllOrbitsMat isEven n (b1 ++ b2) r c =
      evalAllOrbitsMat isEven n b1 r c + evalAllOrbitsMat isEven n b2 r c := by
  unfold evalAllOrbitsMat; dsimp only []
  rw [List.map_append, List.sum_append]

lemma list_split_four {α : Type*} (xs : List α) :
    xs.take 8 ++ (xs.drop 8).take 8 ++ (xs.drop 16).take 8 ++ xs.drop 24 = xs := by
  have h1 : (xs.drop 16).take 8 ++ xs.drop 24 = xs.drop 16 := by
    have : xs.drop 24 = (xs.drop 16).drop 8 := by rw [List.drop_drop]
    rw [this, List.take_append_drop]
  have h2 : (xs.drop 8).take 8 ++ xs.drop 16 = xs.drop 8 := by
    have : xs.drop 16 = (xs.drop 8).drop 8 := by rw [List.drop_drop]
    rw [this, List.take_append_drop]
  rw [List.append_assoc, List.append_assoc, h1, h2, List.take_append_drop]

private lemma evalRow1Block_len (t : WordTree) : ∀ (len cBase : ℕ),
    (evalRow1Block t cBase len).length = len
  | 0, _ => rfl
  | k + 1, cBase => by simp [evalRow1Block, evalRow1Block_len t k (cBase + 1)]

private lemma evalRow1Block_get (t : WordTree) : ∀ (len cBase k : ℕ) (hk : k < len),
    (evalRow1Block t cBase len)[k]'(by rw [evalRow1Block_len]; exact hk) =
      getWordTree 11 (cBase + k) t
  | 0, _, _, hk => by omega
  | len + 1, cBase, 0, _ => by simp [evalRow1Block]
  | len + 1, cBase, k + 1, hk => by
    simp only [evalRow1Block, List.getElem_cons_succ]
    rw [evalRow1Block_get t len (cBase + 1) k (by omega)]
    congr 1; omega

def RowChunksMatch (dim : ℕ) (f : ℕ → ℤ) (chunks : List (List ℤ)) : Prop :=
  ∀ (cBase : ℕ),
    (cBase = 0 → chunks.length = (dim + 15) / 16) ∧
    ∀ (b : ℕ) (hb : b < chunks.length),
      let expLen := if dim - (16 * b) ≤ 16 then dim - (16 * b) else 16
      chunks[b].length = expLen ∧
      ∀ (k : ℕ) (hk : k < chunks[b].length),
        chunks[b][k] = f (16 * b + k)

private lemma evalRow1Chunk_go_len (t : WordTree) (dim : ℕ) : ∀ (nBlk cBase : ℕ),
    (evalRow1Chunk.go dim t nBlk cBase).length = nBlk
  | 0, _ => rfl
  | m + 1, cBase => by simp [evalRow1Chunk.go, evalRow1Chunk_go_len t dim m (cBase + 16)]

private lemma evalRow1Chunk_go_get (t : WordTree) (dim : ℕ) :
    ∀ (nBlk cBase b : ℕ) (hb : b < nBlk),
      let cb := cBase + 16 * b
      let expLen := if dim - cb ≤ 16 then dim - cb else 16
      (evalRow1Chunk.go dim t nBlk cBase)[b]'(by rw [evalRow1Chunk_go_len]; exact hb) =
        evalRow1Block t cb expLen
  | 0, _, _, hb => by omega
  | m + 1, cBase, 0, _ => by simp [evalRow1Chunk.go]
  | m + 1, cBase, b + 1, hb => by
    simp only [evalRow1Chunk.go, List.getElem_cons_succ]
    have h := evalRow1Chunk_go_get t dim m (cBase + 16) b (by omega)
    have hcb : cBase + 16 + 16 * b = cBase + 16 * (b + 1) := by omega
    simpa [hcb] using h

lemma rowChunksMatch_evalRow1Chunk (isEven : Bool) (n h dim : ℕ)
    (hn : n = 2 * h) (hnle : n ≤ 500) (hdim : dim ≤ 256)
    (chunk : List (List (List CutOrbit))) (hbd : BatchesBounded chunk)
    (hok : ∀ grp ∈ chunk, ∀ sub ∈ grp, ∀ orb ∈ sub, (checkSingleOrbit n orb).1 = true) :
    RowChunksMatch dim (fun c => evalAllOrbitsMat isEven n chunk 1 c)
      (evalRow1Chunk isEven n chunk dim) := by
  unfold RowChunksMatch evalRow1Chunk
  set t := evalAllOrbitsBand isEven n 1 2 chunk
  have hgo_len := evalRow1Chunk_go_len t dim ((dim + 15) / 16) 0
  intro _
  refine ⟨fun _ => hgo_len, fun b hb => ?_⟩
  have hb' : b < (dim + 15) / 16 := by rw [← hgo_len]; exact hb
  have hblk := evalRow1Chunk_go_get t dim ((dim + 15) / 16) 0 b hb'
  simp only [zero_add] at hblk
  set expLen := if dim - 16 * b ≤ 16 then dim - 16 * b else 16
  have hbl_len := evalRow1Block_len t expLen (16 * b)
  refine ⟨by rw [hblk, hbl_len], fun k hk => ?_⟩
  have hk' : k < expLen := by rw [hblk, hbl_len] at hk; exact hk
  have heq : (evalRow1Chunk.go dim t ((dim + 15) / 16) 0)[b][k] =
      (evalRow1Block t (16 * b) expLen)[k]'(by rw [hbl_len]; exact hk') := by
    congr 1
  rw [heq, evalRow1Block_get t expLen (16 * b) k hk']
  have hc : 16 * b + k < 256 := by
    dsimp [expLen] at hk'; split_ifs at hk' <;> omega
  have hgt := getWordTree_evalAllOrbitsBand isEven n h 1 2 1 (16 * b + k) hn hnle chunk hbd hok
    (le_refl 1) (by omega) (by omega) hc
  simpa using hgt

private lemma addIntList_len : ∀ (xs ys : List ℤ), xs.length = ys.length →
    (addIntList xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by simp [addIntList, addIntList_len as bs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma addIntList_get : ∀ (xs ys : List ℤ) (hlen : xs.length = ys.length) (k : ℕ) (hk : k < xs.length),
    (addIntList xs ys)[k]'(by rw [addIntList_len xs ys hlen]; exact hk) =
      xs[k] + ys[k]'(by omega)
  | [], [], _, _, hk => by simp at hk
  | _ :: _, _ :: _, _, 0, _ => by simp [addIntList]
  | _ :: as, _ :: bs, hlen, k + 1, hk => by
    simp only [addIntList, List.getElem_cons_succ]
    exact addIntList_get as bs (by simpa using hlen) k (by simp only [List.length_cons] at hk; omega)
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

private lemma addRowChunks_len : ∀ (xs ys : List (List ℤ)), xs.length = ys.length →
    (addRowChunks xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by simp [addRowChunks, addRowChunks_len as bs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private lemma addRowChunks_get : ∀ (xs ys : List (List ℤ)) (hlen : xs.length = ys.length) (b : ℕ) (hb : b < xs.length),
    (addRowChunks xs ys)[b]'(by rw [addRowChunks_len xs ys hlen]; exact hb) =
      addIntList xs[b] (ys[b]'(by omega))
  | [], [], _, _, hb => by simp at hb
  | _ :: _, _ :: _, _, 0, _ => by simp [addRowChunks]
  | _ :: as, _ :: bs, hlen, b + 1, hb => by
    simp only [addRowChunks, List.getElem_cons_succ]
    exact addRowChunks_get as bs (by simpa using hlen) b (by simp only [List.length_cons] at hb; omega)
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

lemma rowChunksMatch_addRowChunks {dim : ℕ} {f1 f2 : ℕ → ℤ} {c1 c2 : List (List ℤ)}
    (h1 : RowChunksMatch dim f1 c1) (h2 : RowChunksMatch dim f2 c2) :
    RowChunksMatch dim (fun c => f1 c + f2 c) (addRowChunks c1 c2) := by
  have hlen1 := (h1 0).1 rfl
  have hlen2 := (h2 0).1 rfl
  have hlen12 : c1.length = c2.length := hlen1.trans hlen2.symm
  have hsp_len := addRowChunks_len c1 c2 hlen12
  intro _
  refine ⟨fun _ => hsp_len.trans hlen1, fun b hb => ?_⟩
  have hb1 : b < c1.length := by omega
  have hb2 : b < c2.length := by omega
  have hm1 := (h1 0).2 b hb1
  have hm2 := (h2 0).2 b hb2
  have hblk := addRowChunks_get c1 c2 hlen12 b hb1
  have hlen_b : c1[b].length = c2[b].length := hm1.1.trans hm2.1.symm
  have hail_len := addIntList_len c1[b] c2[b] hlen_b
  refine ⟨by rw [hblk, hail_len, hm1.1], fun k hk => ?_⟩
  have hk1 : k < c1[b].length := by rw [hblk, hail_len] at hk; exact hk
  have hk2 : k < c2[b].length := by omega
  have hget : (addRowChunks c1 c2)[b][k] =
      (addIntList c1[b] c2[b])[k]'(by rw [hail_len]; exact hk1) := by congr 1
  rw [hget, addIntList_get c1[b] c2[b] hlen_b k hk1, hm1.2 k hk1, hm2.2 k hk2]

lemma wf_blockToRowTree : ∀ (cBase : ℕ) (vs : List ℤ) (t : WordTree),
    WFWordTree 11 t → WFWordTree 11 (blockToRowTree cBase vs t)
  | _, [], _, ht => ht
  | cBase, v :: vs, t, ht => by
    unfold blockToRowTree
    apply wf_blockToRowTree (cBase + 1) vs
    split_ifs
    · exact ht
    · exact wf_addWordTree 11 _ _ ht

lemma getWordTree_blockToRowTree : ∀ (cBase : ℕ) (vs : List ℤ) (t : WordTree) (c : ℕ),
    WFWordTree 11 t → cBase + vs.length ≤ 256 → c < 256 →
    getWordTree 11 c (blockToRowTree cBase vs t) =
      getWordTree 11 c t +
        if h : cBase ≤ c ∧ c < cBase + vs.length then vs[c - cBase]'(by omega) else 0
  | _, [], t, c, _, _, _ => by simp [blockToRowTree]
  | cBase, v :: vs, t, c, ht, hbd, hc => by
    unfold blockToRowTree
    have hbd' : cBase + 1 + vs.length ≤ 256 := by simp only [List.length_cons] at hbd; omega
    have ht' : WFWordTree 11 (if (v == 0) = true then t else addWordTree 11 cBase v t) := by
      split_ifs
      · exact ht
      · exact wf_addWordTree 11 _ _ ht
    rw [getWordTree_blockToRowTree (cBase + 1) vs _ c ht' hbd' hc]
    have hstep : getWordTree 11 c (if (v == 0) = true then t else addWordTree 11 cBase v t) =
        getWordTree 11 c t + (if c = cBase then v else 0) := by
      by_cases hv : v = 0
      · subst hv; simp
      · have hne : (v == 0) = false := by simp [hv]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [getWordTree_addWordTree 11 cBase c v ht (by omega) (by omega)]
    rw [hstep]
    by_cases hcc : c = cBase
    · subst hcc
      have hnot : ¬(c + 1 ≤ c ∧ c < c + 1 + vs.length) := by omega
      have hyes : c ≤ c ∧ c < c + (v :: vs).length := by simp
      simp only [hnot, hyes, and_self, ↓reduceDIte, ↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
      ring
    · by_cases hin : cBase + 1 ≤ c ∧ c < cBase + 1 + vs.length
      · have hyes : cBase ≤ c ∧ c < cBase + (v :: vs).length := by simp; omega
        simp only [hcc, ↓reduceIte, hin, hyes, and_self, ↓reduceDIte]
        have hidx : c - cBase = (c - (cBase + 1)) + 1 := by omega
        have hget : (v :: vs)[c - cBase]'(by simp; omega) = vs[c - (cBase + 1)]'(by omega) := by
          simp only [hidx, List.getElem_cons_succ]
        rw [hget]; ring
      · have hnot : ¬(cBase ≤ c ∧ c < cBase + (v :: vs).length) := by simp; omega
        simp only [hcc, hin, hnot, ↓reduceIte, ↓reduceDIte]; ring

private lemma wf_chunksToRowTree : ∀ (cBase : ℕ) (blks : List (List ℤ)) (t : WordTree),
    WFWordTree 11 t → WFWordTree 11 (chunksToRowTree cBase blks t)
  | _, [], _, ht => ht
  | cBase, blk :: blks, t, ht =>
    wf_chunksToRowTree (cBase + 16) blks _ (wf_blockToRowTree cBase blk t ht)

private lemma getWordTree_chunksToRowTree_aux (dim : ℕ) (f : ℕ → ℤ) (hdim : dim ≤ 256) :
    ∀ (b0 : ℕ) (blks : List (List ℤ)) (t : WordTree),
      WFWordTree 11 t →
      (∀ (j : ℕ) (hj : j < blks.length),
        let cb := 16 * (b0 + j)
        let expLen := if dim - cb ≤ 16 then dim - cb else 16
        blks[j].length = expLen ∧ ∀ (k : ℕ) (hk : k < blks[j].length), blks[j][k] = f (cb + k)) →
      ∀ (c : ℕ), c < dim →
        getWordTree 11 c (chunksToRowTree (16 * b0) blks t) =
          getWordTree 11 c t + (if 16 * b0 ≤ c ∧ c < 16 * (b0 + blks.length) then f c else 0)
  | _, [], t, _, _, c, _ => by simp [chunksToRowTree]
  | b0, blk :: blks, t, ht, hspec, c, hc => by
    unfold chunksToRowTree
    have h0 := hspec 0 (by simp)
    simp only [add_zero, List.getElem_cons_zero] at h0
    have hle16 : blk.length ≤ 16 := by rw [h0.1]; split_ifs <;> omega
    have hshift : 16 * b0 + 16 = 16 * (b0 + 1) := by omega
    rw [hshift, getWordTree_chunksToRowTree_aux dim f hdim (b0 + 1) blks _ (wf_blockToRowTree _ _ _ ht)]
    · by_cases hblk0 : blk.length = 0
      · have hnil : blk = [] := List.eq_nil_of_length_eq_zero hblk0
        subst hnil
        have hge : dim ≤ 16 * b0 := by rw [h0.1] at hblk0; split_ifs at hblk0; omega
        have hnot1 : ¬(16 * (b0 + 1) ≤ c ∧ c < 16 * (b0 + 1 + blks.length)) := by omega
        simp only [blockToRowTree, hnot1, ↓reduceIte, add_zero]
        split_ifs with h0'
        · omega
        · simp
      · have hbd0 : 16 * b0 + blk.length ≤ 256 := by rw [h0.1] at hblk0 ⊢; split_ifs at hblk0 ⊢ <;> omega
        rw [getWordTree_blockToRowTree (16 * b0) blk t c ht hbd0 (by omega)]
        by_cases hin0 : 16 * b0 ≤ c ∧ c < 16 * b0 + blk.length
        · have hnot1 : ¬(16 * (b0 + 1) ≤ c ∧ c < 16 * (b0 + 1 + blks.length)) := by omega
          have hyes : 16 * b0 ≤ c ∧ c < 16 * (b0 + (blk :: blks).length) := by simp only [List.length_cons]; omega
          simp only [hin0, hnot1, hyes, and_self, ↓reduceIte, ↓reduceDIte]
          rw [h0.2 (c - 16 * b0) (by omega)]
          have heq : 16 * b0 + (c - 16 * b0) = c := by omega
          rw [heq]; ring
        · have hiff : (16 * (b0 + 1) ≤ c ∧ c < 16 * (b0 + 1 + blks.length)) ↔
                      (16 * b0 ≤ c ∧ c < 16 * (b0 + (blk :: blks).length)) := by
            rw [h0.1] at hin0; simp only [List.length_cons]; split_ifs at hin0 <;> omega
          simp only [hin0, hiff, ↓reduceDIte]; ring
    · intro j hj
      have h := hspec (j + 1) (by simp; omega)
      have heq : b0 + 1 + j = b0 + (j + 1) := by omega
      simpa [heq] using h
    · exact hc

lemma getWordTree_chunksToRowTree {dim : ℕ} {f : ℕ → ℤ} {chunks : List (List ℤ)}
    (hdim : dim ≤ 256) (hm : RowChunksMatch dim f chunks) {c : ℕ} (hc : c < dim) :
    getWordTree 11 c (chunksToRowTree 0 chunks .zero) = f c := by
  have haux := getWordTree_chunksToRowTree_aux dim f hdim 0 chunks .zero (WFWordTree.zero 11)
    (fun j hj => by simpa using (hm 0).2 j hj) c hc
  have hlen := (hm 0).1 rfl
  have hin : c < 16 * chunks.length := by omega
  simpa [getWordTree_zero, hin] using haux

lemma gershBlock16_congr (isEven : Bool) (sp : LeafSpec) (t1 t2 : WordTree)
    (S_nat dKB2 shiftMid rLo1 rLo2 i jBase pFi uSi : ℕ) :
    ∀ (k : ℕ) (pRs uSs offs : List ℕ),
      (∀ t < pRs.length,
        getWordTree 11 ((i - rLo1) * 256 + (jBase + k + t)) t1 =
        getWordTree 11 ((i - rLo2) * 256 + (jBase + k + t)) t2) →
      gershBlock16OnTheFly isEven sp t1 S_nat dKB2 shiftMid rLo1 i jBase pFi uSi k pRs uSs offs =
      gershBlock16OnTheFly isEven sp t2 S_nat dKB2 shiftMid rLo2 i jBase pFi uSi k pRs uSs offs
  | _, [], [], _, _ => rfl
  | k, pRj :: pRs, uSj :: uSs, offs, heq => by
    unfold gershBlock16OnTheFly; dsimp only []
    have h0 := heq 0 (by simp)
    simp only [add_zero] at h0
    rw [h0]
    have hrest : ∀ t < pRs.length,
        getWordTree 11 ((i - rLo1) * 256 + (jBase + (k + 1) + t)) t1 =
        getWordTree 11 ((i - rLo2) * 256 + (jBase + (k + 1) + t)) t2 := by
      intro t ht
      have h := heq (t + 1) (by simp; omega)
      have ha : jBase + k + (t + 1) = jBase + (k + 1) + t := by omega
      rwa [ha] at h
    by_cases hji : (jBase + k == i) = true
    · simp only [hji, ↓reduceIte]
      split_ifs
      · rfl
      · rw [gershBlock16_congr isEven sp t1 t2 S_nat dKB2 shiftMid rLo1 rLo2 i jBase pFi uSi (k + 1) pRs uSs offs hrest]
      · rfl
      · rw [gershBlock16_congr isEven sp t1 t2 S_nat dKB2 shiftMid rLo1 rLo2 i jBase pFi uSi (k + 1) pRs uSs offs hrest]
    · simp only [hji, Bool.false_eq_true, ↓reduceIte]
      rw [gershBlock16_congr isEven sp t1 t2 S_nat dKB2 shiftMid rLo1 rLo2 i jBase pFi uSi (k + 1) pRs uSs _ hrest]
  | _, [], _ :: _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl

/-- Extract per-row `gershRowAllBlocksOnTheFly` from `checkRowBand8`. -/
private lemma checkRowBand8_go_sound (isEven : Bool) (sp : LeafSpec)
    (S_nat dKB2 shiftMid rLo : ℕ) (bRevGroups uSumGroups : List (List ℕ)) (cutTree : WordTree) :
    ∀ (i0 : ℕ) (pFs uSs : List ℕ),
      checkRowBand8.go isEven sp S_nat dKB2 shiftMid rLo bRevGroups uSumGroups cutTree i0 pFs uSs = true →
      ∃ hlen : pFs.length = uSs.length,
        ∀ (k : ℕ) (hk : k < pFs.length),
          gershRowAllBlocksOnTheFly isEven sp cutTree S_nat dKB2 shiftMid rLo (i0 + k)
            pFs[k] (uSs[k]'(by omega)) 0 bRevGroups uSumGroups 0 [] = true
  | _, [], [], _ => ⟨rfl, fun _ hk => by simp at hk⟩
  | i0, pf :: pfs, us :: uss, hok => by
    unfold checkRowBand8.go at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨ihlen, ihrow⟩ := checkRowBand8_go_sound isEven sp S_nat dKB2 shiftMid rLo bRevGroups uSumGroups cutTree
      (i0 + 1) pfs uss hok.2
    refine ⟨by simp [ihlen], fun k hk => ?_⟩
    cases k with
    | zero => simpa using hok.1
    | succ k' =>
      have h := ihrow k' (by simp only [List.length_cons] at hk; omega)
      have ha : i0 + 1 + k' = i0 + (k' + 1) := by omega
      simpa [ha] using h
  | _, [], _ :: _, hok => by simp [checkRowBand8.go] at hok
  | _, _ :: _, [], hok => by simp [checkRowBand8.go] at hok

lemma checkRowBand8_row_sound (isEven : Bool) (sp : LeafSpec)
    (batches : List (List (List CutOrbit))) (S_nat dKB2 shiftMid rLo : ℕ)
    (bRevGroups uSumGroups : List (List ℕ)) (pF_band uS_band : List ℕ)
    (hok : checkRowBand8 isEven sp batches S_nat dKB2 shiftMid rLo bRevGroups uSumGroups pF_band uS_band = true) :
    ∃ hlen : pF_band.length = uS_band.length,
      ∀ (k : ℕ) (hk : k < pF_band.length),
        gershRowAllBlocksOnTheFly isEven sp
          (evalAllOrbitsBand isEven sp.n rLo (rLo + pF_band.length) batches)
          S_nat dKB2 shiftMid rLo (rLo + k) pF_band[k] (uS_band[k]'(by omega))
          0 bRevGroups uSumGroups 0 [] = true := by
  unfold checkRowBand8 at hok
  exact checkRowBand8_go_sound isEven sp S_nat dKB2 shiftMid rLo bRevGroups uSumGroups _ rLo pF_band uS_band hok

/-! ### 8c. EO Quadratic Form Evaluation of Cut Orbits -/

def quadSum (D : ℕ) (M : ℕ → ℕ → ℤ) (y : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range D, ∑ c ∈ Finset.range D, (M r c : ℝ) * y r * y c

private lemma quadSum_zero (D : ℕ) (y : ℕ → ℝ) : quadSum D (fun _ _ => 0) y = 0 := by
  simp [quadSum]

private lemma quadSum_add (D : ℕ) (M1 M2 : ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    quadSum D (fun r c => M1 r c + M2 r c) y = quadSum D M1 y + quadSum D M2 y := by
  unfold quadSum
  simp_rw [Int.cast_add, add_mul, Finset.sum_add_distrib]

private lemma quadSum_list_sum {α : Type*} (D : ℕ) (xs : List α) (f : α → ℕ → ℕ → ℤ) (y : ℕ → ℝ) :
    quadSum D (fun r c => (xs.map fun a => f a r c).sum) y =
      (xs.map fun a => quadSum D (f a) y).sum := by
  induction xs with
  | nil => simp [quadSum]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [quadSum_add, ih]

private lemma quadSum_dirMat {D r0 c0 : ℕ} (hr0 : r0 < D) (hc0 : c0 < D) (d : ℤ) (y : ℕ → ℝ) :
    quadSum D (dirMat r0 c0 d) y = (d : ℝ) * y r0 * y c0 := by
  unfold quadSum dirMat
  rw [Finset.sum_eq_single r0]
  · rw [Finset.sum_eq_single c0]
    · simp
    · intro c _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr hc0) hmem
  · intro r _ hne
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_range.mpr hr0) hmem

private lemma quadSum_symMat {D r0 c0 : ℕ} (hr0 : r0 < D) (hc0 : c0 < D) (d : ℤ) (y : ℕ → ℝ) :
    quadSum D (symMat r0 c0 d) y = 2 * (d : ℝ) * y r0 * y c0 := by
  unfold symMat
  rw [quadSum_add, quadSum_dirMat hr0 hc0, quadSum_dirMat hc0 hr0]; ring

private lemma eo_even_val {n h a : ℕ} (hn : n = 2 * h) (ha : a ≤ n) (δ : ℝ) (z : ℕ → ℝ) :
    let ye : ℕ → ℝ := fun r =>
      if r = 0 then δ else if r - 1 = h then z h else (z (r - 1) + z (n - (r - 1))) / 2
    evenRow n a < h + 2 ∧ ye (evenRow n a) = (z a + z (n - a)) / 2 := by
  intro ye
  unfold evenRow
  by_cases hlt : a < h
  · have hle : a ≤ n - a := by omega
    simp only [hle, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    dsimp [ye]; simp only [Nat.add_sub_cancel_left, show ¬(1 + a = 0) by omega, show ¬(a = h) by omega, ↓reduceIte]
  · by_cases heq : a = h
    · subst heq
      have hle : a ≤ n - a := by omega
      have hna : n - a = a := by omega
      simp only [hle, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      dsimp [ye]; simp [hna]
    · have hgt : ¬(a ≤ n - a) := by omega
      simp only [hgt, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      have hnn : n - (n - a) = a := by omega
      dsimp [ye]
      simp only [show ¬(1 + (n - a) = 0) by omega, show ¬(n - a = h) by omega,
        Nat.add_sub_cancel_left, hnn, ↓reduceIte]
      ring

private lemma eo_odd_val {n h a : ℕ} (hn : n = 2 * h) (ha : a ≤ n) (z : ℕ → ℝ) :
    let yo : ℕ → ℝ := fun r =>
      if r = 0 then 1 else (z (r - 1) - z (n - (r - 1))) / 2
    (oddRowSign n h a).1 < h + 1 ∧
    ((oddRowSign n h a).2 : ℝ) * yo (oddRowSign n h a).1 = (z a - z (n - a)) / 2 := by
  intro yo
  unfold oddRowSign
  by_cases heq : a = h
  · subst heq
    have hna : n - a = a := by omega
    simp [hna]
  · by_cases hlt : a < h
    · simp only [heq, beq_iff_eq, hlt, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      dsimp [yo]; simp only [Nat.add_sub_cancel_left, show ¬(1 + a = 0) by omega, ↓reduceIte]; ring
    · simp only [heq, beq_iff_eq, hlt, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      have hnn : n - (n - a) = a := by omega
      dsimp [yo]
      simp only [show ¬(1 + (n - a) = 0) by omega, Nat.add_sub_cancel_left, hnn, ↓reduceIte]
      ring

private lemma quadSum_subZPairMat {n h a b : ℕ} (hn : n = 2 * h) (ha : a ≤ n) (hb : b ≤ n)
    (d : ℤ) (δ : ℝ) (z : ℕ → ℝ) :
    let yo : ℕ → ℝ := fun r => if r = 0 then 1 else (z (r - 1) - z (n - (r - 1))) / 2
    let ye : ℕ → ℝ := fun r =>
      if r = 0 then δ else if r - 1 = h then z h else (z (r - 1) + z (n - (r - 1))) / 2
    quadSum (h + 1) (subZPairMat false n h a b d) yo +
    quadSum (h + 2) (subZPairMat true n h a b d) ye =
      -(d : ℝ) * (z a * z b + z (n - a) * z (n - b)) := by
  intro yo ye
  have hea := eo_even_val hn ha δ z
  have heb := eo_even_val hn hb δ z
  have hoa := eo_odd_val hn ha z
  have hob := eo_odd_val hn hb z
  have he : quadSum (h + 2) (subZPairMat true n h a b d) ye =
      -2 * (d : ℝ) * ye (evenRow n a) * ye (evenRow n b) := by
    unfold subZPairMat
    simp only [↓reduceIte]
    rw [quadSum_symMat hea.1 heb.1]; push_cast; ring
  have ho : quadSum (h + 1) (subZPairMat false n h a b d) yo =
      -2 * (d : ℝ) * (((oddRowSign n h a).2 : ℝ) * yo (oddRowSign n h a).1) *
        (((oddRowSign n h b).2 : ℝ) * yo (oddRowSign n h b).1) := by
    unfold subZPairMat
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : ((oddRowSign n h a).2 == 0 || (oddRowSign n h b).2 == 0) = true
    · simp only [h0, ↓reduceIte, quadSum_zero]
      simp only [Bool.or_eq_true, beq_iff_eq] at h0
      rcases h0 with ha0 | hb0
      · simp [ha0]
      · simp [hb0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      rw [quadSum_symMat hoa.1 hob.1]; push_cast; ring
  dsimp only [yo, ye] at ho he hea heb hoa hob
  rw [ho, he, hea.2, heb.2, hoa.2, hob.2]; ring

private lemma quadSum_subRow0ZMat {n h a : ℕ} (hn : n = 2 * h) (ha : a ≤ n)
    (d : ℤ) (δ : ℝ) (z : ℕ → ℝ) :
    let yo : ℕ → ℝ := fun r => if r = 0 then 1 else (z (r - 1) - z (n - (r - 1))) / 2
    let ye : ℕ → ℝ := fun r =>
      if r = 0 then δ else if r - 1 = h then z h else (z (r - 1) + z (n - (r - 1))) / 2
    quadSum (h + 1) (subRow0ZMat false n h a d) yo +
    quadSum (h + 2) (subRow0ZMat true n h a d) ye =
      -(d : ℝ) * (z a - z (n - a)) := by
  intro yo ye
  have hoa := eo_odd_val hn ha z
  have he : quadSum (h + 2) (subRow0ZMat true n h a d) ye = 0 := by
    unfold subRow0ZMat; simp [quadSum_zero]
  have ho : quadSum (h + 1) (subRow0ZMat false n h a d) yo =
      -2 * (d : ℝ) * (((oddRowSign n h a).2 : ℝ) * yo (oddRowSign n h a).1) := by
    unfold subRow0ZMat
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : ((oddRowSign n h a).2 == 0) = true
    · simp only [h0, ↓reduceIte, quadSum_zero]
      simp [beq_iff_eq.mp h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      rw [quadSum_symMat (by omega) hoa.1]
      have hy0 : yo 0 = 1 := rfl
      rw [hy0]; push_cast; ring
  rw [ho, he, hoa.2]; ring

private lemma quadSum_subRow1ZMat {n h a : ℕ} (hn : n = 2 * h) (ha : a ≤ n)
    (d : ℤ) (δ : ℝ) (z : ℕ → ℝ) :
    let yo : ℕ → ℝ := fun r => if r = 0 then 1 else (z (r - 1) - z (n - (r - 1))) / 2
    let ye : ℕ → ℝ := fun r =>
      if r = 0 then δ else if r - 1 = h then z h else (z (r - 1) + z (n - (r - 1))) / 2
    quadSum (h + 1) (subRow1ZMat false n h a d) yo +
    quadSum (h + 2) (subRow1ZMat true n h a d) ye =
      -(d : ℝ) * δ * (z a + z (n - a)) := by
  intro yo ye
  have hea := eo_even_val hn ha δ z
  have ho : quadSum (h + 1) (subRow1ZMat false n h a d) yo = 0 := by
    unfold subRow1ZMat; simp [quadSum_zero]
  have he : quadSum (h + 2) (subRow1ZMat true n h a d) ye =
      -2 * (d : ℝ) * δ * ye (evenRow n a) := by
    unfold subRow1ZMat
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [quadSum_symMat (by omega) hea.1]
    have hy0 : ye 0 = δ := rfl
    rw [hy0]; push_cast; ring
  dsimp only [yo, ye] at ho he hea
  rw [ho, he, hea.2]; ring

private lemma evalPairSum_eq_double_sum : ∀ (terms : List (ℕ × ℤ)) (z : ℕ → ℝ),
    terms.Nodup → (∀ p ∈ terms, ∀ q ∈ terms, p.1 = q.1 → p = q) →
    2 * evalPairSum (terms.map fun (v, c) => (z v, c)) =
      (terms.map fun (vp, cp) =>
        (terms.map fun (vq, cq) =>
          if vq == vp then (0 : ℝ) else (cp : ℝ) * (cq : ℝ) * z vp * z vq).sum).sum := by
  intro terms z hnod huniq
  induction terms with
  | nil => simp [evalPairSum]
  | cons p rest ih =>
    rcases p with ⟨vp, cp⟩
    have huniq' : ∀ a ∈ rest, ∀ b ∈ rest, a.1 = b.1 → a = b :=
      fun a ha b hb => huniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have hne_rest : ∀ q ∈ rest, q.1 ≠ vp := by
      intro q hq heq
      have := huniq q (List.mem_cons_of_mem _ hq) (vp, cp) List.mem_cons_self heq
      subst this; exact (List.nodup_cons.mp hnod).1 hq
    simp only [List.map_cons, List.sum_cons, evalPairSum, beq_self_eq_true, ↓reduceIte, zero_add]
    have hlin : ∀ (xs : List (ℕ × ℤ)), (∀ q ∈ xs, q.1 ≠ vp) →
        (xs.map fun (vq, cq) => if vq == vp then (0 : ℝ) else (cp : ℝ) * (cq : ℝ) * z vp * z vq).sum =
          (cp : ℝ) * z vp * evalLin (xs.map fun (v, c) => (z v, c)) := by
      intro xs
      induction xs with
      | nil => intro _; simp [evalLin]
      | cons q qs ihq =>
        intro hall
        rcases q with ⟨vq, cq⟩
        have hqne : vq ≠ vp := hall (vq, cq) List.mem_cons_self
        have hqs : ∀ x ∈ qs, x.1 ≠ vp := fun x hx => hall x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, evalLin, beq_eq_false_iff_ne.mpr hqne, Bool.false_eq_true, ↓reduceIte, ihq hqs]
        ring
    have h1 := hlin rest hne_rest
    have h2 : (rest.map fun (vq, cq) =>
        (if vp == vq then (0 : ℝ) else (cq : ℝ) * (cp : ℝ) * z vq * z vp) +
        (rest.map fun (vr, cr) => if vr == vq then (0 : ℝ) else (cq : ℝ) * (cr : ℝ) * z vq * z vr).sum).sum =
        (cp : ℝ) * z vp * evalLin (rest.map fun (v, c) => (z v, c)) +
        (rest.map fun (vq, cq) =>
          (rest.map fun (vr, cr) => if vr == vq then (0 : ℝ) else (cq : ℝ) * (cr : ℝ) * z vq * z vr).sum).sum := by
      have hsplit : ∀ (xs : List (ℕ × ℤ)) (f g : ℕ × ℤ → ℝ),
          (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
        intro xs f g; induction xs with
        | nil => simp
        | cons x xs ihx => simp only [List.map_cons, List.sum_cons, ihx]; ring
      rw [hsplit]
      congr 1
      have hcomm : (rest.map fun (vq, cq) => if vp == vq then (0 : ℝ) else (cq : ℝ) * (cp : ℝ) * z vq * z vp) =
          (rest.map fun (vq, cq) => if vq == vp then (0 : ℝ) else (cp : ℝ) * (cq : ℝ) * z vp * z vq) := by
        refine List.map_congr_left fun q _ => ?_
        rcases q with ⟨vq, cq⟩; dsimp only []
        by_cases h : vp = vq
        · simp [h]
        · simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h), Bool.false_eq_true, ↓reduceIte]; ring
      rw [hcomm, h1]
    rw [h1, h2, ← ih (List.nodup_cons.mp hnod).2 huniq']; ring

private lemma checkStrictlyInc_nodup_uniq : ∀ (prev n : ℕ) (terms : List (ℕ × ℤ)),
    checkStrictlyInc prev n terms = true →
    terms.Nodup ∧ (∀ p ∈ terms, ∀ q ∈ terms, p.1 = q.1 → p = q)
  | _, _, [], _ => ⟨List.nodup_nil, fun _ hp => nomatch hp⟩
  | prev, n, (v, c) :: rest, h => by
    unfold checkStrictlyInc at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
    have ⟨hnod, huniq⟩ := checkStrictlyInc_nodup_uniq v n rest h.2
    have hgt : ∀ p ∈ rest, v < p.1 := fun p hp => (checkStrictlyInc_bounds v n rest h.2 p hp).1
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => absurd (hgt _ hmem) (lt_irrefl v), hnod⟩, ?_⟩
    intro p hp q hq heq
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (hgt q hq') (by omega)
    · exact absurd (hgt p hp') (by omega)
    · exact huniq p hp' q hq' heq

private lemma hypInstanceQuad_refl_eq {n : ℕ} {sb bw hw : ℤ}
    (hsb : sb = 0 ∨ sb = 1 ∨ sb = -1) {terms : List (ℕ × ℤ)} (_hbnd : ∀ p ∈ terms, p.1 ≤ n)
    (z : ℕ → ℝ) :
    let termsR := terms.reverse.map (fun (v, c) => (n - v, c))
    let bwR := if sb != 0 then sb * bw else 0
    hypInstanceQuad n sb bwR hw termsR z = hypInstanceQuad n sb bw hw terms (fun i => z (n - i)) := by
  intro termsR bwR
  have hlin_rev : ∀ (l : List (ℝ × ℤ)), evalLin l.reverse = evalLin l := by
    intro l; induction l with
    | nil => rfl
    | cons p r ih =>
      have happ : ∀ (a b : List (ℝ × ℤ)), evalLin (a ++ b) = evalLin a + evalLin b := by
        intro a b; induction a with
        | nil => simp [evalLin]
        | cons x a iha => simp only [List.cons_append, evalLin, iha]; ring
      simp only [List.reverse_cons, happ, evalLin, ih]; ring
  have hpair_rev : ∀ (l : List (ℝ × ℤ)), evalPairSum l.reverse = evalPairSum l := by
    intro l; induction l with
    | nil => rfl
    | cons p r ih =>
      have happ_lin : ∀ (a b : List (ℝ × ℤ)), evalLin (a ++ b) = evalLin a + evalLin b := by
        intro a b; induction a with
        | nil => simp [evalLin]
        | cons x a iha => simp only [List.cons_append, evalLin, iha]; ring
      have happ_pair : ∀ (a b : List (ℝ × ℤ)),
          evalPairSum (a ++ b) = evalPairSum a + evalLin a * evalLin b + evalPairSum b := by
        intro a b; induction a with
        | nil => simp [evalPairSum, evalLin]
        | cons x a iha => simp only [List.cons_append, evalPairSum, evalLin, happ_lin, iha]; ring
      simp only [List.reverse_cons, happ_pair, evalPairSum, evalLin, ih, hlin_rev]; ring
  have hmap_eq : (termsR.map fun (v, c) => (z v, c)) = (terms.map fun (v, c) => (z (n - v), c)).reverse := by
    dsimp [termsR]; rw [List.map_map, ← List.map_reverse]; rfl
  unfold hypInstanceQuad
  rw [hmap_eq, hpair_rev, hlin_rev]
  rcases hsb with rfl | rfl | rfl
  · simp
  · dsimp only [bwR]
    simp only [bne_iff_ne, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, one_mul, Int.cast_one, Nat.sub_zero, Nat.sub_self]
    ring
  · dsimp only [bwR]
    simp only [bne_iff_ne, ne_eq, Int.reduceNeg, neg_eq_zero, one_ne_zero, not_false_eq_true, ↓reduceIte, neg_mul, one_mul, Int.cast_neg, Int.cast_one, Nat.sub_zero, Nat.sub_self]
    ring

private lemma quadSum_applyHypInstanceMat {n h : ℕ} (hn : n = 2 * h)
    {sb bw hw : ℤ} (hsb : sb = 0 ∨ sb = 1 ∨ sb = -1)
    {terms : List (ℕ × ℤ)} (hinc : checkStrictlyInc 0 n terms = true)
    (δ : ℝ) (z : ℕ → ℝ) :
    let yo : ℕ → ℝ := fun r => if r = 0 then 1 else (z (r - 1) - z (n - (r - 1))) / 2
    let ye : ℕ → ℝ := fun r =>
      if r = 0 then δ else if r - 1 = h then z h else (z (r - 1) + z (n - (r - 1))) / 2
    quadSum (h + 1) (applyHypInstanceMat false n h sb bw hw terms) yo +
    quadSum (h + 2) (applyHypInstanceMat true n h sb bw hw terms) ye =
      (hypInstanceQuad n sb bw hw terms z +
       hypInstanceQuad n sb bw hw terms (fun i => z (n - i))) / 2 := by
  intro yo ye
  have hbnd := checkStrictlyInc_bounds 0 n terms hinc
  have ⟨hnod, huniq⟩ := checkStrictlyInc_nodup_uniq 0 n terms hinc
  unfold applyHypInstanceMat
  rw [quadSum_add, quadSum_add]
  -- 1. Pairwise part
  have hpair : quadSum (h + 1) (hypPairMat false n h hw terms) yo +
      quadSum (h + 2) (hypPairMat true n h hw terms) ye =
      -(hw : ℝ) * (2 * evalPairSum (terms.map fun (v, c) => (z v, c)) +
                   2 * evalPairSum (terms.map fun (v, c) => (z (n - v), c))) / 2 := by
    unfold hypPairMat
    rw [quadSum_list_sum, quadSum_list_sum]
    have hcombine : ∀ (xs : List (ℕ × ℤ)), (∀ p ∈ xs, p.1 ≤ n) →
        (xs.map fun (vp, cp) =>
          quadSum (h + 1) (fun r c =>
            let (rp, sp) := oddRowSign n h vp
            if sp == 0 then 0
            else (terms.map fun (vq, cq) =>
              if vq == vp then 0
              else let (rq, sq) := oddRowSign n h vq
                   if sq == 0 then 0 else dirMat rp rq (-(sp * sq * cp * cq * hw)) r c).sum) yo).sum +
        (xs.map fun (vp, cp) =>
          quadSum (h + 2) (fun r c =>
            (terms.map fun (vq, cq) =>
              if vq == vp then 0
              else dirMat (evenRow n vp) (evenRow n vq) (-(1 * 1 * cp * cq * hw)) r c).sum) ye).sum =
        -(hw : ℝ) / 2 * (xs.map fun (vp, cp) =>
          (terms.map fun (vq, cq) =>
            if vq == vp then (0 : ℝ)
            else (cp : ℝ) * (cq : ℝ) * (z vp * z vq + z (n - vp) * z (n - vq))).sum).sum := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons p rest ih =>
        rcases p with ⟨vp, cp⟩
        have hvp : vp ≤ n := hxs (vp, cp) List.mem_cons_self
        have hrest : ∀ q ∈ rest, q.1 ≤ n := fun q hq => hxs q (List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, List.sum_cons]
        have hop := eo_odd_val hn hvp z
        have hep := eo_even_val hn hvp δ z
        have hinner :
            quadSum (h + 1) (fun r c =>
              let (rp, sp) := oddRowSign n h vp
              if sp == 0 then 0
              else (terms.map fun (vq, cq) =>
                if vq == vp then 0
                else let (rq, sq) := oddRowSign n h vq
                     if sq == 0 then 0 else dirMat rp rq (-(sp * sq * cp * cq * hw)) r c).sum) yo +
            quadSum (h + 2) (fun r c =>
              (terms.map fun (vq, cq) =>
                if vq == vp then 0
                else dirMat (evenRow n vp) (evenRow n vq) (-(1 * 1 * cp * cq * hw)) r c).sum) ye =
            -(hw : ℝ) / 2 * (terms.map fun (vq, cq) =>
              if vq == vp then (0 : ℝ)
              else (cp : ℝ) * (cq : ℝ) * (z vp * z vq + z (n - vp) * z (n - vq))).sum := by
          have ho_eq : quadSum (h + 1) (fun r c =>
              let (rp, sp) := oddRowSign n h vp
              if sp == 0 then 0
              else (terms.map fun (vq, cq) =>
                if vq == vp then 0
                else let (rq, sq) := oddRowSign n h vq
                     if sq == 0 then 0 else dirMat rp rq (-(sp * sq * cp * cq * hw)) r c).sum) yo =
              (terms.map fun (vq, cq) =>
                if vq == vp then (0 : ℝ)
                else -((cp : ℝ) * (cq : ℝ) * (hw : ℝ)) *
                  (((oddRowSign n h vp).2 : ℝ) * yo (oddRowSign n h vp).1) *
                  (((oddRowSign n h vq).2 : ℝ) * yo (oddRowSign n h vq).1)).sum := by
            by_cases hsp : ((oddRowSign n h vp).2 == 0) = true
            · simp only [hsp, ↓reduceIte, quadSum_zero]
              have h0 : (oddRowSign n h vp).2 = 0 := beq_iff_eq.mp hsp
              symm; refine List.sum_eq_zero fun x hx => ?_
              rcases List.mem_map.mp hx with ⟨⟨vq, cq⟩, _, rfl⟩
              simp [h0]
            · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
              rw [quadSum_list_sum]
              congr 1; refine List.map_congr_left fun q hq => ?_
              rcases q with ⟨vq, cq⟩; dsimp only []
              by_cases hv : (vq == vp) = true
              · simp [hv, quadSum_zero]
              · simp only [hv, Bool.false_eq_true, ↓reduceIte]
                by_cases hsq : ((oddRowSign n h vq).2 == 0) = true
                · simp [quadSum_zero, beq_iff_eq.mp hsq]
                · simp only [hsq, Bool.false_eq_true, ↓reduceIte]
                  have hoq := eo_odd_val hn (le_of_lt (hbnd (vq, cq) hq).2) z
                  rw [quadSum_dirMat hop.1 hoq.1]; push_cast; ring
          have he_eq : quadSum (h + 2) (fun r c =>
              (terms.map fun (vq, cq) =>
                if vq == vp then 0
                else dirMat (evenRow n vp) (evenRow n vq) (-(1 * 1 * cp * cq * hw)) r c).sum) ye =
              (terms.map fun (vq, cq) =>
                if vq == vp then (0 : ℝ)
                else -((cp : ℝ) * (cq : ℝ) * (hw : ℝ)) * ye (evenRow n vp) * ye (evenRow n vq)).sum := by
            rw [quadSum_list_sum]
            congr 1; refine List.map_congr_left fun q hq => ?_
            rcases q with ⟨vq, cq⟩; dsimp only []
            by_cases hv : (vq == vp) = true
            · simp [hv, quadSum_zero]
            · simp only [hv, Bool.false_eq_true, ↓reduceIte]
              have heq := eo_even_val hn (le_of_lt (hbnd (vq, cq) hq).2) δ z
              rw [quadSum_dirMat hep.1 heq.1]; push_cast; ring
          rw [ho_eq, he_eq]
          -- Sum the two term-by-term maps!
          have hsum_add : ∀ (l : List (ℕ × ℤ)), (∀ q ∈ l, q.1 ≤ n) →
              (l.map fun (vq, cq) =>
                if vq == vp then (0 : ℝ)
                else -((cp : ℝ) * (cq : ℝ) * (hw : ℝ)) *
                  (((oddRowSign n h vp).2 : ℝ) * yo (oddRowSign n h vp).1) *
                  (((oddRowSign n h vq).2 : ℝ) * yo (oddRowSign n h vq).1)).sum +
              (l.map fun (vq, cq) =>
                if vq == vp then (0 : ℝ)
                else -((cp : ℝ) * (cq : ℝ) * (hw : ℝ)) * ye (evenRow n vp) * ye (evenRow n vq)).sum =
              -(hw : ℝ) / 2 * (l.map fun (vq, cq) =>
                if vq == vp then (0 : ℝ)
                else (cp : ℝ) * (cq : ℝ) * (z vp * z vq + z (n - vp) * z (n - vq))).sum := by
            intro l hl; induction l with
            | nil => simp
            | cons q l' ihl =>
              rcases q with ⟨vq, cq⟩
              have hvq := hl (vq, cq) List.mem_cons_self
              have hoq := eo_odd_val hn hvq z
              have heq := eo_even_val hn hvq δ z
              simp only [List.map_cons, List.sum_cons]
              rw [mul_add, ← ihl (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
              by_cases hv : (vq == vp) = true
              · simp [hv]
              · simp only [hv, Bool.false_eq_true, ↓reduceIte]
                dsimp only [yo, ye] at hop hep hoq heq ⊢
                rw [hop.2, hep.2, hoq.2, heq.2]; ring
          exact hsum_add terms (fun q hq => le_of_lt (hbnd q hq).2)
        linarith [ih hrest, hinner]
    have hc := hcombine terms (fun p hp => le_of_lt (hbnd p hp).2)
    have hsplit : (terms.map fun (p : ℕ × ℤ) =>
        (terms.map fun (q : ℕ × ℤ) =>
          if q.1 == p.1 then (0 : ℝ)
          else (p.2 : ℝ) * (q.2 : ℝ) * (z p.1 * z q.1 + z (n - p.1) * z (n - q.1))).sum).sum =
        (terms.map fun (p : ℕ × ℤ) =>
          (terms.map fun (q : ℕ × ℤ) =>
            if q.1 == p.1 then (0 : ℝ) else (p.2 : ℝ) * (q.2 : ℝ) * z p.1 * z q.1).sum).sum +
        (terms.map fun (p : ℕ × ℤ) =>
          (terms.map fun (q : ℕ × ℤ) =>
            if q.1 == p.1 then (0 : ℝ) else (p.2 : ℝ) * (q.2 : ℝ) * z (n - p.1) * z (n - q.1)).sum).sum := by
      have hadd_map : ∀ {α : Type} (l : List α) (f g : α → ℝ),
          (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
        intro α l f g; induction l with
        | nil => simp
        | cons x l ihl => simp only [List.map_cons, List.sum_cons, ihl]; ring
      rw [← hadd_map terms (fun (p : ℕ × ℤ) => (terms.map fun (q : ℕ × ℤ) => if q.1 == p.1 then (0 : ℝ) else (p.2 : ℝ) * (q.2 : ℝ) * z p.1 * z q.1).sum)
            (fun (p : ℕ × ℤ) => (terms.map fun (q : ℕ × ℤ) => if q.1 == p.1 then (0 : ℝ) else (p.2 : ℝ) * (q.2 : ℝ) * z (n - p.1) * z (n - q.1)).sum)]
      congr 1; refine List.map_congr_left fun p _ => ?_
      rw [← hadd_map terms (fun (q : ℕ × ℤ) => if q.1 == p.1 then (0 : ℝ) else (p.2 : ℝ) * (q.2 : ℝ) * z p.1 * z q.1)
            (fun (q : ℕ × ℤ) => if q.1 == p.1 then (0 : ℝ) else (p.2 : ℝ) * (q.2 : ℝ) * z (n - p.1) * z (n - q.1))]
      congr 1; refine List.map_congr_left fun q _ => ?_
      split_ifs <;> ring
    rw [evalPairSum_eq_double_sum terms z hnod huniq,
        evalPairSum_eq_double_sum terms (fun i => z (n - i)) hnod huniq]
    have hsim_e : (terms.map fun (vp, cp) =>
        quadSum (h + 2) (fun r c =>
          let (rp, sp) := (evenRow n vp, (1 : ℤ))
          if sp == 0 then 0
          else (terms.map fun (vq, cq) =>
            if vq == vp then 0
            else let (rq, sq) := (evenRow n vq, (1 : ℤ))
                 if sq == 0 then 0 else dirMat rp rq (-(sp * sq * cp * cq * hw)) r c).sum) ye).sum =
        (terms.map fun (vp, cp) =>
          quadSum (h + 2) (fun r c =>
            (terms.map fun (vq, cq) =>
              if vq == vp then 0
              else dirMat (evenRow n vp) (evenRow n vq) (-(1 * 1 * cp * cq * hw)) r c).sum) ye).sum := by
      congr 1
    simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
    rw [hsim_e, hc, hsplit]; ring
  -- 2. Wrapped-boundary part
  have hwb : quadSum (h + 1) (hypWbMat false n h sb bw hw terms) yo +
      quadSum (h + 2) (hypWbMat true n h sb bw hw terms) ye =
      -(hw : ℝ) * ((if sb = 0 then (0 : ℝ) else (bw : ℝ) * (z 0 + (sb : ℝ) * z n) * evalLin (terms.map fun (v, c) => (z v, c))) +
                   (if sb = 0 then (0 : ℝ) else (bw : ℝ) * (z (n - 0) + (sb : ℝ) * z (n - n)) * evalLin (terms.map fun (v, c) => (z (n - v), c)))) := by
    by_cases hnil : terms = []
    · subst hnil; unfold hypWbMat; simp [quadSum_zero, evalLin]
    have h0_lt : 1 < h + 1 := by
      rcases List.exists_mem_of_ne_nil terms hnil with ⟨p, hp⟩
      have := hbnd p hp; omega
    have hlin_comb : ∀ (l : List (ℕ × ℤ)),
        (l.map fun (v, cv) => (cv : ℝ) * (z v + z (n - v))).sum =
          evalLin (l.map fun (v, c) => (z v, c)) + evalLin (l.map fun (v, c) => (z (n - v), c)) := by
      intro l; induction l with
      | nil => simp [evalLin]
      | cons p l ihl => rcases p with ⟨v, cv⟩; simp only [List.map_cons, List.sum_cons, evalLin]; rw [ihl]; ring
    have hlin_sub : ∀ (l : List (ℕ × ℤ)),
        (l.map fun (v, cv) => (cv : ℝ) * (z v - z (n - v))).sum =
          evalLin (l.map fun (v, c) => (z v, c)) - evalLin (l.map fun (v, c) => (z (n - v), c)) := by
      intro l; induction l with
      | nil => simp [evalLin]
      | cons p l ihl => rcases p with ⟨v, cv⟩; simp only [List.map_cons, List.sum_cons, evalLin]; rw [ihl]; ring
    rcases hsb with rfl | rfl | rfl
    · unfold hypWbMat; simp [quadSum_zero]
    · -- sb = 1: Even active, Odd zero
      have ho0 : quadSum (h + 1) (hypWbMat false n h 1 bw hw terms) yo = 0 := by
        unfold hypWbMat; simp [quadSum_zero]
      have he1 : quadSum (h + 2) (hypWbMat true n h 1 bw hw terms) ye =
          -(hw : ℝ) * (bw : ℝ) * (z 0 + z n) *
            (terms.map fun (v, cv) => (cv : ℝ) * (z v + z (n - v))).sum := by
        unfold hypWbMat
        simp only [Int.reduceNeg, Int.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [quadSum_list_sum]
        have hye1 : ye 1 = (z 0 + z n) / 2 := by
          dsimp [ye]; simp [show ¬(1 - 1 = h) by omega]
        have hterm : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, p.1 ≤ n) →
            (l.map fun (v, cv) => quadSum (h + 2) (symMat 1 (evenRow n v) (-(2 * (bw * cv) * hw))) ye).sum =
            -(hw : ℝ) * (bw : ℝ) * (z 0 + z n) *
              (l.map fun (v, cv) => (cv : ℝ) * (z v + z (n - v))).sum := by
          intro l hl; induction l with
          | nil => simp
          | cons p l ihl =>
            rcases p with ⟨v, cv⟩
            have hv := hl (v, cv) List.mem_cons_self
            have hev := eo_even_val hn hv δ z
            simp only [List.map_cons, List.sum_cons, mul_add]
            rw [ihl (fun x hx => hl x (List.mem_cons_of_mem _ hx)),
                quadSum_symMat (by omega) hev.1, hye1]
            dsimp only [ye] at hev ⊢
            rw [hev.2]
            push_cast; ring
        exact hterm terms (fun p hp => le_of_lt (hbnd p hp).2)
      rw [ho0, he1, hlin_comb terms]
      simp only [show ¬((1 : ℤ) = 0) by omega, ↓reduceIte, Nat.sub_zero, Nat.sub_self, Int.cast_one, one_mul]
      ring
    · -- sb = -1: Odd active, Even zero
      have he0 : quadSum (h + 2) (hypWbMat true n h (-1) bw hw terms) ye = 0 := by
        unfold hypWbMat; simp [quadSum_zero]
      have ho1 : quadSum (h + 1) (hypWbMat false n h (-1) bw hw terms) yo =
          -(hw : ℝ) * (bw : ℝ) * (z 0 - z n) *
            (terms.map fun (v, cv) => (cv : ℝ) * (z v - z (n - v))).sum := by
        unfold hypWbMat
        simp only [Int.reduceNeg, Int.reduceBEq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [quadSum_list_sum]
        have hyo1 : yo 1 = (z 0 - z n) / 2 := by simp [yo]
        have hterm : ∀ (l : List (ℕ × ℤ)), (∀ p ∈ l, p.1 ≤ n) →
            (l.map fun (v, cv) =>
              quadSum (h + 1) (fun r c =>
                let (ov, sv) := oddRowSign n h v
                if sv == 0 then 0 else symMat 1 ov (-(2 * sv * (bw * cv) * hw)) r c) yo).sum =
            -(hw : ℝ) * (bw : ℝ) * (z 0 - z n) *
              (l.map fun (v, cv) => (cv : ℝ) * (z v - z (n - v))).sum := by
          intro l hl; induction l with
          | nil => simp
          | cons p l ihl =>
            rcases p with ⟨v, cv⟩
            have hv := hl (v, cv) List.mem_cons_self
            have hov := eo_odd_val hn hv z
            simp only [List.map_cons, List.sum_cons, mul_add]
            rw [ihl (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
            by_cases hsv : ((oddRowSign n h v).2 == 0) = true
            · simp only [hsv, ↓reduceIte, quadSum_zero]
              have hv0 : (oddRowSign n h v).2 = 0 := beq_iff_eq.mp hsv
              have hz_eq : z v - z (n - v) = 0 := by
                have := hov.2; rw [hv0] at this; simp at this; linarith
              rw [hz_eq]; ring
            · simp only [hsv, Bool.false_eq_true, ↓reduceIte]
              rw [quadSum_symMat (by omega) hov.1, hyo1]
              have hv_val := hov.2
              push_cast
              have halg : 2 * -(2 * ((oddRowSign n h v).2 : ℝ) * ((bw : ℝ) * (cv : ℝ)) * (hw : ℝ)) *
                  ((z 0 - z n) / 2) * yo (oddRowSign n h v).1 =
                  -(hw : ℝ) * (bw : ℝ) * (z 0 - z n) * ((cv : ℝ) * (2 * (((oddRowSign n h v).2 : ℝ) * yo (oddRowSign n h v).1))) := by ring
              rw [halg, hv_val]; ring
        exact hterm terms (fun p hp => le_of_lt (hbnd p hp).2)
      rw [he0, ho1, hlin_sub terms]
      simp only [show ¬((-1 : ℤ) = 0) by omega, ↓reduceIte, Nat.sub_zero, Nat.sub_self, Int.cast_neg, Int.cast_one]
      ring
  unfold hypInstanceQuad
  linarith

private lemma oddRowSign_refl {n h v : ℕ} (hn : n = 2 * h) (hv : v ≤ n) :
    (oddRowSign n h (n - v)).1 = (oddRowSign n h v).1 ∧
    (oddRowSign n h (n - v)).2 = -(oddRowSign n h v).2 := by
  unfold oddRowSign
  by_cases h1 : v = h
  · subst h1; have : n - v = v := by omega
    rw [this]; simp
  · by_cases h2 : v < h
    · have ha : (n - v == h) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hb : ¬(n - v < h) := by omega
      have hc : (v == h) = false := beq_eq_false_iff_ne.mpr h1
      simp only [ha, hb, hc, h2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by norm_num⟩
    · have ha : (n - v == h) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hb : n - v < h := by omega
      have hc : (v == h) = false := beq_eq_false_iff_ne.mpr h1
      simp only [ha, hb, hc, h2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, by norm_num⟩

lemma integral_evalOrbitMat_quad_le {N n h : ℕ} (hN : 1 ≤ N) (hn : n = 2 * h) (hn2 : 2 ≤ n)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (orb : CutOrbit) (hok : (checkSingleOrbit n orb).1 = true) :
    let yo : ℝ → ℕ → ℝ := fun u r => if r = 0 then 1 else (binZ N n A B (r - 1) u - binZ N n A B (n - (r - 1)) u) / 2
    let ye : ℝ → ℕ → ℝ := fun u r =>
      if r = 0 then deltaU u else if r - 1 = h then binZ N n A B h u
      else (binZ N n A B (r - 1) u + binZ N n A B (n - (r - 1)) u) / 2
    ∫ u in (0 : ℝ)..1,
      (quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) orb) (yo u) +
       quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) orb) (ye u)) ≤
      8 * (n : ℝ) ^ 4 * ((checkSingleOrbit n orb).2 : ℝ) := by
  intro yo ye
  have hint_orb := integral_orbitQuad_le hN hn2 hdisj hunion orb hok
  cases orb with
  | hyp isSelf sb bw terms wq =>
    have hsb_pm : sb = 0 ∨ sb = 1 ∨ sb = -1 := by
      unfold checkSingleOrbit at hok
      by_cases h0 : sb = 0
      · exact Or.inl h0
      · by_cases h1 : sb = 1
        · exact Or.inr (Or.inl h1)
        · by_cases hm : sb = -1
          · exact Or.inr (Or.inr hm)
          · exfalso; simp [isPmOne, h0, h1, hm] at hok
    have hinc : checkStrictlyInc 0 n terms = true := by
      unfold checkSingleOrbit at hok
      by_contra hne
      have hf : checkStrictlyInc 0 n terms = false := Bool.eq_false_iff.mpr hne
      simp [hf] at hok
    have hbnd := checkStrictlyInc_bounds 0 n terms hinc
    by_cases hs : isSelf = true
    · subst hs
      -- For `isSelf = true`, `quadSum_applyHypInstanceMat` gives `(hyp(z) + hyp(zRefl)) / 2`,
      -- and `hyp(zRefl) = hyp(termsR, z)` satisfies the exact same pointwise bound!
      have hbw0 : sb = 0 → bw = 0 := by
        intro h0; unfold checkSingleOrbit at hok
        by_contra hc; simp [h0, hc] at hok
      have hbw1 : sb ≠ 0 → bw = 1 ∨ bw = -1 := by
        intro hne; unfold checkSingleOrbit at hok
        by_contra hc; push Not at hc
        have h1 : (sb != 0) = true := by simp [hne]
        have h0 : (sb == 0) = false := by simp [hne]
        have h2 : isPmOne bw = false := by unfold isPmOne; simp [hc.1, hc.2]
        simp [h1, h0, h2] at hok
      have hodd : ((if sb ≠ 0 then bw else 0) + sumTermsC terms) % 2 ≠ 0 := by
        unfold checkSingleOrbit at hok
        intro hz
        have hdvd : (2 : ℤ) ∣ (if sb = 0 then 0 else bw) + sumTermsC terms :=
          Int.dvd_of_emod_eq_zero (by by_cases h : sb = 0 <;> simp [h] at hz ⊢ <;> exact hz)
        simp [hdvd] at hok
      have hne_nil : terms ≠ [] := by
        unfold checkSingleOrbit at hok
        intro hnil; subst hnil; simp at hok
      have hwq_ne : wq ≠ 0 := by
        unfold checkSingleOrbit at hok
        intro h0; subst h0; simp at hok
      have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) (.hyp true sb bw terms wq)) (yo u) +
          quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) (.hyp true sb bw terms wq)) (ye u) ≤
            8 * (n : ℝ) ^ 4 * ((checkSingleOrbit n (.hyp true sb bw terms wq)).2 : ℝ) := by
        intro u hu
        unfold evalOrbitMat
        simp only [↓reduceIte]
        rw [quadSum_applyHypInstanceMat hn hsb_pm hinc (deltaU u) (fun i => binZ N n A B i u)]
        set hw : ℤ := 24 * Int.ofNat (n ^ 4) * Int.ofNat wq
        have hhw : 0 ≤ hw := by
          have h1 : (0 : ℤ) ≤ Int.ofNat (n ^ 4) := Int.natCast_nonneg _
          have h2 : (0 : ℤ) ≤ Int.ofNat wq := Int.natCast_nonneg _
          dsimp [hw]; positivity
        have hq1 := hypInstanceQuad_le hN hn2 hdisj hunion hhw hsb_pm hbw0 hbw1 hbnd hodd hu.1 hu.2
        have hrefl := hypInstanceQuad_refl_eq (bw := bw) (hw := 24 * Int.ofNat (n ^ 4) * Int.ofNat wq) hsb_pm (fun p hp => le_of_lt (hbnd p hp).2) (fun i => binZ N n A B i u)
        dsimp only at hrefl
        rw [← hrefl]
        let termsR := terms.reverse.map (fun (v, c) => (n - v, c))
        let bwR := if sb != 0 then sb * bw else 0
        have hbndR : ∀ p ∈ termsR, 0 < p.1 ∧ p.1 < n := by
          intro p hp; rcases List.mem_map.mp hp with ⟨⟨v, c⟩, hm, rfl⟩
          have ⟨h1, h2⟩ := hbnd (v, c) (List.mem_reverse.mp hm)
          dsimp only at h1 h2 ⊢; exact ⟨by omega, by omega⟩
        have hbwR0 : sb = 0 → bwR = 0 := fun h0 => by dsimp [bwR]; simp [h0]
        have hbwR1 : sb ≠ 0 → bwR = 1 ∨ bwR = -1 := fun hne => by
          dsimp [bwR]; simp [hne]
          rcases hsb_pm with rfl | rfl | rfl
          · exact absurd rfl hne
          · simpa using hbw1 hne
          · rcases hbw1 hne with h1 | h1 <;> simp [h1]
        have hoddR : ((if sb ≠ 0 then bwR else 0) + sumTermsC termsR) % 2 ≠ 0 := by
          rw [sumTermsC_reverse_map]; dsimp [bwR]
          rcases hsb_pm with rfl | rfl | rfl
          · simpa using hodd
          · simpa using hodd
          · simp only [ne_eq, Int.reduceNeg, neg_eq_zero, one_ne_zero, not_false_eq_true, ↓reduceIte,
              neg_mul, one_mul, bne_iff_ne] at hodd ⊢
            omega
        have hq2 := hypInstanceQuad_le hN hn2 hdisj hunion hhw hsb_pm hbwR0 hbwR1 hbndR hoddR hu.1 hu.2
        have hsqR : (if sb ≠ 0 then bwR * bwR else 0) + sumTermsCSq termsR =
            (if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms := by
          rw [sumTermsCSq_reverse_map]; dsimp [bwR]
          rcases hsb_pm with rfl | rfl | rfl <;> simp
        rw [hsqR] at hq2
        have hcost : ((checkSingleOrbit n (.hyp true sb bw terms wq)).2 : ℝ) =
            3 * (((if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms : ℤ) - 1 : ℝ) * (wq : ℝ) := by
          unfold checkSingleOrbit
          have h1 : (wq == 0 || terms.isEmpty) = false := by
            simp [hwq_ne, List.isEmpty_iff.not.mpr hne_nil]
          have h2 : (!(sb == 0 || isPmOne sb)) = false := by
            rcases hsb_pm with rfl | rfl | rfl <;> simp [isPmOne]
          have h3 : (sb == 0 && bw != 0) = false := by
            by_cases h0 : sb = 0
            · simp [h0, hbw0 h0]
            · simp [h0]
          have h4 : (sb != 0 && !isPmOne bw) = false := by
            by_cases h0 : sb = 0
            · simp [h0]
            · rcases hbw1 h0 with h1' | h1' <;> simp [isPmOne, h1']
          have h6 : (((if sb != 0 then bw else 0) + sumTermsC terms) % 2 == 0) = false := by
            have hif : (if (sb != 0) = true then bw else 0) = (if sb ≠ 0 then bw else 0) := by
              by_cases h : sb = 0 <;> simp [h]
            rw [hif, beq_eq_false_iff_ne]; exact hodd
          simp only [h1, h2, h3, h4, hinc, Bool.not_true, h6, Bool.false_eq_true, ↓reduceIte, one_mul]
          have hif2 : (if (sb != 0) = true then bw * bw else 0) = (if sb ≠ 0 then bw * bw else 0) := by
            by_cases h : sb = 0 <;> simp [h]
          rw [hif2]
          have hge1 : (1 : ℤ) ≤ (if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms := by
            have hpos : ∀ l : List (ℕ × ℤ), 0 ≤ sumTermsCSq l := by
              intro l; induction l with
              | nil => simp [sumTermsCSq]
              | cons p r ih => simp only [sumTermsCSq]; nlinarith
            have hnn : 0 ≤ (if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms := by
              split_ifs <;> nlinarith [hpos terms]
            have hpar : ∀ l : List (ℕ × ℤ), sumTermsCSq l % 2 = sumTermsC l % 2 := by
              intro l; induction l with
              | nil => simp [sumTermsCSq, sumTermsC]
              | cons p r ih =>
                simp only [sumTermsCSq, sumTermsC]
                have hmod := Int.mul_emod p.2 p.2 2
                have h2' : p.2 % 2 = 0 ∨ p.2 % 2 = 1 := by omega
                rcases h2' with h' | h' <;> [rw [h'] at hmod; rw [h'] at hmod] <;> omega
            have hpar_tot : ((if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms) % 2 =
                ((if sb ≠ 0 then bw else 0) + sumTermsC terms) % 2 := by
              have := hpar terms
              by_cases hs0 : sb = 0
              · simp [hs0, this]
              · simp only [ne_eq, hs0, not_false_eq_true, ↓reduceIte]
                rcases hbw1 hs0 with rfl | rfl <;> omega
            omega
          have htoNat : ((((if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms - 1).toNat : ℤ) : ℝ) =
              (((if sb ≠ 0 then bw * bw else 0) + sumTermsCSq terms - 1 : ℤ) : ℝ) := by
            rw [Int.toNat_of_nonneg (by omega)]
          push_cast at htoNat ⊢
          rw [htoNat]
        rw [hcost]; dsimp [hw, bwR, termsR] at hq1 hq2 ⊢
        push_cast at hq1 hq2 ⊢
        linarith
      have hcont : Continuous (fun u =>
          quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) (.hyp true sb bw terms wq)) (yo u) +
          quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) (.hyp true sb bw terms wq)) (ye u)) := by
        have hzc : ∀ i, Continuous (binZ N n A B i) := fun i => continuous_binZ hN (by omega) A B i
        have hyoc : ∀ r, Continuous (fun u => yo u r) := fun r => by
          dsimp [yo]; split_ifs <;> fun_prop
        have hyec : ∀ r, Continuous (fun u => ye u r) := fun r => by
          dsimp [ye]; unfold deltaU; split_ifs <;> fun_prop
        unfold quadSum
        fun_prop
      have hint := intervalIntegral.integral_mono_on (by norm_num)
        (hcont.intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
      simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using hint
    · -- `isSelf = false`: the sum of the two EO quadratic forms equals `orbitQuad` identically!
      have hsf : isSelf = false := Bool.eq_false_iff.mpr hs
      subst hsf
      have heq_fn : ∀ u,
          quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) (.hyp false sb bw terms wq)) (yo u) +
          quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) (.hyp false sb bw terms wq)) (ye u) =
          orbitQuad n (.hyp false sb bw terms wq) (deltaU u) (fun i => binZ N n A B i u) := by
        intro u
        unfold evalOrbitMat orbitQuad
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [quadSum_add, quadSum_add]
        have h1 := quadSum_applyHypInstanceMat hn (bw := bw) (hw := 24 * Int.ofNat (n ^ 4) * Int.ofNat wq) hsb_pm hinc (deltaU u) (fun i => binZ N n A B i u)
        -- For `termsR`, use `hypInstanceQuad_refl_eq` + symmetry of `applyHypInstanceMat` under reflection!
        -- Even simpler: `applyHypInstanceMat` on `(sb, bwR, termsR)` has the EXACT same EO matrix as `(sb, bw, terms)`!
        have hpair_rev : ∀ (isEv : Bool) (r c : ℕ),
            hypPairMat isEv n h (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)
              (terms.reverse.map fun (v, cv) => (n - v, cv)) r c =
            hypPairMat isEv n h (24 * Int.ofNat (n ^ 4) * Int.ofNat wq) terms r c := by
          intro isEv r c
          unfold hypPairMat
          have hsr : ∀ {α : Type} (l : List α) (f : α → ℤ),
              (l.reverse.map f).sum = (l.map f).sum := fun l f => by rw [List.map_reverse, List.sum_reverse]
          rw [List.map_map, hsr terms]
          congr 1; refine List.map_congr_left fun p hp => ?_
          rcases p with ⟨vp, cp⟩
          have hvp := le_of_lt (hbnd (vp, cp) hp).2
          dsimp only [Function.comp_apply]
          cases isEv
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hop := oddRowSign_refl hn hvp
            rw [hop.1, hop.2]
            by_cases hsp : ((oddRowSign n h vp).2 == 0) = true
            · have hv0 := beq_iff_eq.mp hsp; simp [hv0]
            · have hv0 : (oddRowSign n h vp).2 ≠ 0 := fun h' => hsp (beq_iff_eq.mpr h')
              have hneg0 : (-(oddRowSign n h vp).2 == 0) = false := by simp [hv0]
              simp only [hsp, hneg0, Bool.false_eq_true, ↓reduceIte]
              rw [List.map_map, hsr terms]
              congr 1; refine List.map_congr_left fun q hq => ?_
              rcases q with ⟨vq, cq⟩
              have hvq := le_of_lt (hbnd (vq, cq) hq).2
              dsimp only [Function.comp_apply]
              have hoq := oddRowSign_refl hn hvq
              have hveq : ((n - vq) == (n - vp)) = (vq == vp) := by
                by_cases h' : vq = vp <;> simp [h', show n - vq = n - vp ↔ vq = vp by omega]
              rw [hveq, hoq.1, hoq.2]
              by_cases hv' : (vq == vp) = true
              · simp [hv']
              · simp only [hv', Bool.false_eq_true, ↓reduceIte]
                by_cases hsq : ((oddRowSign n h vq).2 == 0) = true
                · have hq0 := beq_iff_eq.mp hsq; simp [hq0]
                · have hq0 : (oddRowSign n h vq).2 ≠ 0 := fun h' => hsq (beq_iff_eq.mpr h')
                  have hnegq : (-(oddRowSign n h vq).2 == 0) = false := by simp [hq0]
                  simp only [hsq, hnegq, Bool.false_eq_true, ↓reduceIte]
                  congr 1; ring
          · simp only [↓reduceIte]
            have hep : evenRow n (n - vp) = evenRow n vp := by unfold evenRow; split_ifs <;> omega
            rw [hep, List.map_map, hsr terms]
            refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
            rcases q with ⟨vq, cq⟩
            have hvq := le_of_lt (hbnd (vq, cq) hq).2
            dsimp only [Function.comp_apply]
            have heq_row : evenRow n (n - vq) = evenRow n vq := by unfold evenRow; split_ifs <;> omega
            have hveq : ((n - vq) == (n - vp)) = (vq == vp) := by
              by_cases h' : vq = vp <;> simp [h', show n - vq = n - vp ↔ vq = vp by omega]
            rw [hveq, heq_row]
        have happ_rev : ∀ (isEv : Bool) (r c : ℕ),
            applyHypInstanceMat isEv n h sb (if sb != 0 then sb * bw else 0)
              (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)
              (terms.reverse.map fun (v, cv) => (n - v, cv)) r c =
            applyHypInstanceMat isEv n h sb bw (24 * Int.ofNat (n ^ 4) * Int.ofNat wq) terms r c := by
          intro isEv r c
          unfold applyHypInstanceMat
          rw [hpair_rev isEv r c,
              hypWbMat_reverse_eq isEv n h hn sb bw _ hsb_pm terms (fun p hp => le_of_lt (hbnd p hp).2) r c]
        have hq_eq : quadSum (h + 1) (applyHypInstanceMat false n h sb (if sb != 0 then sb * bw else 0)
              (24 * Int.ofNat (n ^ 4) * Int.ofNat wq) (terms.reverse.map fun (v, cv) => (n - v, cv))) (yo u) =
            quadSum (h + 1) (applyHypInstanceMat false n h sb bw (24 * Int.ofNat (n ^ 4) * Int.ofNat wq) terms) (yo u) := by
          unfold quadSum; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [happ_rev false r c]
        have hq_eq2 : quadSum (h + 2) (applyHypInstanceMat true n h sb (if sb != 0 then sb * bw else 0)
              (24 * Int.ofNat (n ^ 4) * Int.ofNat wq) (terms.reverse.map fun (v, cv) => (n - v, cv))) (ye u) =
            quadSum (h + 2) (applyHypInstanceMat true n h sb bw (24 * Int.ofNat (n ^ 4) * Int.ofNat wq) terms) (ye u) := by
          unfold quadSum; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [happ_rev true r c]
        rw [hq_eq, hq_eq2]
        have hrefl := hypInstanceQuad_refl_eq (bw := bw) (hw := 24 * Int.ofNat (n ^ 4) * Int.ofNat wq) hsb_pm (fun p hp => le_of_lt (hbnd p hp).2) (fun i => binZ N n A B i u)
        dsimp only at hrefl
        rw [hrefl]; linarith
      simp_rw [heq_fn]; exact hint_orb
  | bnd isSelf a b sgn wq =>
    have hb_le : b ≤ n := by
      unfold checkSingleOrbit at hok
      by_contra hgt
      have h1 : (b == n) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h2 : ¬(b < n) := by omega
      simp [h1, h2] at hok
    have heq_fn : ∀ u,
        quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) (.bnd isSelf a b sgn wq)) (yo u) +
        quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) (.bnd isSelf a b sgn wq)) (ye u) =
        orbitQuad n (.bnd isSelf a b sgn wq) (deltaU u) (fun i => binZ N n A B i u) := by
      intro u; unfold evalOrbitMat orbitQuad
      by_cases hc : (a == 0 && b == n && isSelf) = true
      · simp only [hc, ↓reduceIte]
        have h1 := quadSum_subZPairMat hn (Nat.zero_le n) (le_refl n) (sgn * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun i => binZ N n A B i u)
        dsimp only [yo, ye] at h1 ⊢
        rw [h1]; simp; ring
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [quadSum_add, quadSum_add]
        have h1 := quadSum_subZPairMat hn (Nat.zero_le n) hb_le (sgn * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun i => binZ N n A B i u)
        have h2 := quadSum_subZPairMat hn (Nat.sub_le n b) (le_refl n) (sgn * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun i => binZ N n A B i u)
        have hnb : n - (n - b) = b := by omega
        dsimp only [yo, ye] at h1 h2 ⊢
        simp only [Nat.sub_zero, Nat.sub_self, hnb, Int.cast_mul, Int.ofNat_eq_natCast] at h1 h2 ⊢
        push_cast at h1 h2 ⊢
        linarith
    simp_rw [heq_fn]; exact hint_orb
  | dbnd isSelf typ i sa sb wq =>
    have heq_fn : ∀ u,
        quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) (.dbnd isSelf typ i sa sb wq)) (yo u) +
        quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) (.dbnd isSelf typ i sa sb wq)) (ye u) =
        orbitQuad n (.dbnd isSelf typ i sa sb wq) (deltaU u) (fun i => binZ N n A B i u) := by
      intro u; unfold evalOrbitMat orbitQuad
      by_cases ht1 : (typ == 1) = true
      · simp only [ht1, ↓reduceIte]
        have hi_le : i ≤ n := by
          unfold checkSingleOrbit at hok
          have hty1 : typ = 1 := beq_iff_eq.mp ht1
          subst hty1
          by_contra hgt
          have h2 : ¬(i < n) := by omega
          simp [h2] at hok
        simp only [quadSum_add]
        have ha1 := quadSum_subRow0ZMat hn (Nat.zero_le n) (sa * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
        have ha2 := quadSum_subRow0ZMat hn hi_le (sb * (12 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
        have ha3 := quadSum_subRow1ZMat hn hi_le (-(sb * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq))) (deltaU u) (fun j => binZ N n A B j u)
        have ha4 := quadSum_subZPairMat hn (Nat.zero_le n) hi_le (sa * sb * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
        have ha5 := quadSum_subRow0ZMat hn (le_refl n) ((-sa) * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
        have ha6 := quadSum_subRow0ZMat hn (Nat.sub_le n i) ((-sb) * (12 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
        have ha7 := quadSum_subRow1ZMat hn (Nat.sub_le n i) ((-sb) * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
        have ha8 := quadSum_subZPairMat hn (le_refl n) (Nat.sub_le n i) ((-sa) * (-sb) * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
        have hni : n - (n - i) = i := by omega
        dsimp only [yo, ye] at ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ⊢
        simp only [Nat.sub_zero, Nat.sub_self, hni, Int.cast_mul, Int.cast_neg, Int.ofNat_eq_natCast] at ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ⊢
        push_cast at ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ⊢
        linarith
      · simp only [ht1, Bool.false_eq_true, ↓reduceIte]
        by_cases ht3 : (typ == 3 && isSelf) = true
        · simp only [ht3, ↓reduceIte, quadSum_add]
          have hsb_eq : sb = -sa := by
            unfold checkSingleOrbit at hok
            simp only [Bool.and_eq_true, beq_iff_eq] at ht3
            simp only [ht3.1, ht3.2] at hok
            by_contra hne
            have hf : (sb == -sa) = false := by simp [hne]
            simp [hf] at hok
          have ha1 := quadSum_subRow0ZMat hn (Nat.zero_le n) (sa * (12 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
          have ha2 := quadSum_subRow0ZMat hn (le_refl n) (sb * (12 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
          have ha3 := quadSum_subRow1ZMat hn (Nat.zero_le n) (sa * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
          have ha4 := quadSum_subRow1ZMat hn (le_refl n) (-(sb * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq))) (deltaU u) (fun j => binZ N n A B j u)
          have ha5 := quadSum_subZPairMat hn (Nat.zero_le n) (le_refl n) (sa * sb * (24 * Int.ofNat (n ^ 4) * Int.ofNat wq)) (deltaU u) (fun j => binZ N n A B j u)
          subst hsb_eq
          dsimp only [yo, ye] at ha1 ha2 ha3 ha4 ha5 ⊢
          simp only [Nat.sub_zero, Nat.sub_self, Int.cast_mul, Int.cast_neg, Int.ofNat_eq_natCast] at ha1 ha2 ha3 ha4 ha5 ⊢
          push_cast at ha1 ha2 ha3 ha4 ha5 ⊢
          linarith
        · simp only [ht3, Bool.false_eq_true, ↓reduceIte, quadSum_add]
          have ha1 := quadSum_subZPairMat hn (Nat.zero_le n) (le_refl n) (24 * Int.ofNat (n ^ 4) * Int.ofNat wq) (deltaU u) (fun j => binZ N n A B j u)
          dsimp only [yo, ye] at ha1 ⊢
          simp only [Nat.sub_zero, Nat.sub_self, Int.cast_mul, Int.ofNat_eq_natCast] at ha1 ⊢
          push_cast at ha1 ⊢
          linarith
    simp_rw [heq_fn]; exact hint_orb

/-! ### 9. Master Pure-H Leaf Soundness (`leaf_lower_bound`) -/

private lemma continuous_quadSum (D : ℕ) (M : ℕ → ℕ → ℤ) (y : ℝ → ℕ → ℝ) (hy : ∀ r, Continuous (fun u => y u r)) :
    Continuous (fun u => quadSum D M (y u)) := by
  unfold quadSum; fun_prop

private lemma integral_list_sum {α : Type*} (xs : List α) (f : α → ℝ → ℝ)
    (hc : ∀ a ∈ xs, Continuous (f a)) :
    ∫ u in (0 : ℝ)..1, (xs.map fun a => f a u).sum =
      (xs.map fun a => ∫ u in (0 : ℝ)..1, f a u).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hca : Continuous (f a) := hc a List.mem_cons_self
    have hcxs : Continuous (fun u => (xs.map fun x => f x u).sum) := by
      have hgen : ∀ l : List α, (∀ x ∈ l, Continuous (f x)) → Continuous (fun u => (l.map fun x => f x u).sum) := by
        intro l; induction l with
        | nil => intro _; simpa using continuous_const
        | cons b bs ihb =>
          intro hcl; simp only [List.map_cons, List.sum_cons]
          exact (hcl b List.mem_cons_self).add (ihb fun x hx => hcl x (List.mem_cons_of_mem _ hx))
      exact hgen xs fun x hx => hc x (List.mem_cons_of_mem _ hx)
    rw [intervalIntegral.integral_add (hca.intervalIntegrable (μ := volume) _ _)
          (hcxs.intervalIntegrable (μ := volume) _ _),
        ih fun x hx => hc x (List.mem_cons_of_mem _ hx)]

lemma integral_evalAllOrbitsMat_quad_le {N n h : ℕ} (hN : 1 ≤ N) (hn : n = 2 * h) (hn2 : 2 ≤ n)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (batches : List (List (List CutOrbit))) (hbd : BatchesBounded batches) (cost6 : ℕ)
    (hok : checkAllOrbits n batches = (true, cost6)) :
    let yo : ℝ → ℕ → ℝ := fun u r => if r = 0 then 1 else (binZ N n A B (r - 1) u - binZ N n A B (n - (r - 1)) u) / 2
    let ye : ℝ → ℕ → ℝ := fun u r =>
      if r = 0 then deltaU u else if r - 1 = h then binZ N n A B h u
      else (binZ N n A B (r - 1) u + binZ N n A B (n - (r - 1)) u) / 2
    ∫ u in (0 : ℝ)..1,
      (quadSum (h + 1) (evalAllOrbitsMat false n batches) (yo u) +
       quadSum (h + 2) (evalAllOrbitsMat true n batches) (ye u)) ≤
      8 * (n : ℝ) ^ 4 * (cost6 : ℝ) := by
  intro yo ye
  have ⟨hall_ok, hcost⟩ := checkAllOrbits_sound n batches hbd cost6 hok
  have hzc : ∀ i, Continuous (binZ N n A B i) := fun i => continuous_binZ hN (by omega) A B i
  have hyoc : ∀ r, Continuous (fun u => yo u r) := fun r => by dsimp [yo]; split_ifs <;> fun_prop
  have hyec : ∀ r, Continuous (fun u => ye u r) := fun r => by dsimp [ye]; unfold deltaU; split_ifs <;> fun_prop
  have hh : n / 2 = h := by omega
  have hsum_add : ∀ {α : Type} (l : List α) (f g : α → ℝ),
      (l.map f).sum + (l.map g).sum = (l.map fun x => f x + g x).sum := by
    intro α l f g; induction l with
    | nil => simp
    | cons x l ihl => simp only [List.map_cons, List.sum_cons]; rw [← ihl]; ring
  have hrew : ∀ u,
      quadSum (h + 1) (evalAllOrbitsMat false n batches) (yo u) +
      quadSum (h + 2) (evalAllOrbitsMat true n batches) (ye u) =
      (batches.map fun grp =>
        (grp.map fun sub =>
          (sub.map fun orb =>
            quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) orb) (yo u) +
            quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) orb) (ye u)).sum).sum).sum := by
    intro u
    unfold evalAllOrbitsMat; dsimp only []
    rw [hh, quadSum_list_sum, quadSum_list_sum, hsum_add batches]
    congr 1; refine List.map_congr_left fun grp _ => ?_
    rw [quadSum_list_sum, quadSum_list_sum, hsum_add grp]
    congr 1; refine List.map_congr_left fun sub _ => ?_
    rw [quadSum_list_sum, quadSum_list_sum, hsum_add sub]
  simp_rw [hrew]
  have hc_orb : ∀ orb : CutOrbit, Continuous (fun u =>
      quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) orb) (yo u) +
      quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) orb) (ye u)) := fun orb =>
    (continuous_quadSum (h + 1) _ yo hyoc).add (continuous_quadSum (h + 2) _ ye hyec)
  have hc_sub : ∀ sub : List CutOrbit, Continuous (fun u =>
      (sub.map fun orb =>
        quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) orb) (yo u) +
        quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) orb) (ye u)).sum) := by
    intro sub; induction sub with
    | nil => simpa using continuous_const
    | cons o os ih => simp only [List.map_cons, List.sum_cons]; exact (hc_orb o).add ih
  have hc_grp : ∀ grp : List (List CutOrbit), Continuous (fun u =>
      (grp.map fun sub =>
        (sub.map fun orb =>
          quadSum (h + 1) (evalOrbitMat false n h (Int.ofNat (n ^ 4)) orb) (yo u) +
          quadSum (h + 2) (evalOrbitMat true n h (Int.ofNat (n ^ 4)) orb) (ye u)).sum).sum) := by
    intro grp; induction grp with
    | nil => simpa using continuous_const
    | cons s ss ih => simp only [List.map_cons, List.sum_cons]; exact (hc_sub s).add ih
  rw [integral_list_sum batches _ (fun grp _ => hc_grp grp)]
  have hle_list : ∀ {α : Type} (l : List α) (f g : α → ℝ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg; induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg x List.mem_cons_self) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
  have hmul_cast : ∀ {α : Type} (c : ℝ) (l : List α) (f : α → ℕ),
      c * (((l.map f).sum : ℕ) : ℝ) = (l.map fun x => c * (f x : ℝ)).sum := by
    intro α c l f; induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, ih]
  rw [hcost, hmul_cast]
  refine hle_list batches _ _ fun grp hgrp => ?_
  rw [integral_list_sum grp _ (fun sub _ => hc_sub sub), hmul_cast]
  refine hle_list grp _ _ fun sub hsub => ?_
  rw [integral_list_sum sub _ (fun orb _ => hc_orb orb), hmul_cast]
  refine hle_list sub _ _ fun orb horb => ?_
  exact integral_evalOrbitMat_quad_le hN hn hn2 hdisj hunion orb (hall_ok grp hgrp sub hsub orb horb)

/-! ### 9b. `checkV4Lags` & `overlapLag` Upper Bound -/

private lemma checkV4Lags_sound (sp : LeafSpec) :
    ∀ (prevJ : ℕ) (xs : List (ℕ × ℕ)) (sx s6jx : ℕ),
      checkV4Lags sp prevJ xs = (true, sx, s6jx) →
      (∀ p ∈ xs, prevJ < p.1 ∧ p.1 < sp.n ∧ 0 < p.2 ∧
        (p.2 : ℤ) ≤ getMu sp (sp.n + p.1) ∧ (p.2 : ℤ) ≤ getMu sp (sp.n - p.1)) ∧
      (xs.map Prod.fst).Nodup ∧
      sx = (xs.map Prod.snd).sum ∧
      s6jx = (xs.map fun (j, xq) => 6 * j * xq).sum
  | _, [], sx, s6jx, h => by
    unfold checkV4Lags at h
    simp only [Prod.mk.injEq] at h
    exact ⟨(fun _ hm => nomatch hm), List.nodup_nil, h.2.1.symm, h.2.2.symm⟩
  | prevJ, (j, xq) :: rest, sx, s6jx, h => by
    unfold checkV4Lags at h
    dsimp only [] at h
    by_cases h1 : (!(decide (prevJ < j) && decide (j < sp.n) && decide (0 < xq))) = true
    · simp [h1] at h
    simp only [h1, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast] at h
    by_cases h2 : (!(decide ((xq : ℤ) ≤ getMu sp (sp.n + j)) && decide ((xq : ℤ) ≤ getMu sp (sp.n - j)))) = true
    · simp [h2] at h
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at h1 h2
    obtain ⟨⟨h1a, h1b⟩, h1c⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    cases hc : checkV4Lags sp j rest with
    | mk ok p =>
      rcases p with ⟨sx', s6'⟩
      rw [hc] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have ih := checkV4Lags_sound sp j rest sx' s6' hc
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hm
        · exact ⟨h1a, h1b, h1c, h2a, h2b⟩
        · have hqm := ih.1 q hm
          exact ⟨lt_trans h1a hqm.1, hqm.2.1, hqm.2.2.1, hqm.2.2.2.1, hqm.2.2.2.2⟩
      · refine List.nodup_cons.mpr ⟨?_, ih.2.1⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨q, hq, heq⟩
        have hgt := (ih.1 q hq).1; omega
      · simp [ih.2.2.1]; omega
      · simp [ih.2.2.2]; omega

private lemma integral_deltaU_sq : ∫ u in (0 : ℝ)..1, (deltaU u) ^ 2 = 1 / 12 := by
  have h := integral_quarter_sub_deltaU_sq
  have hc : Continuous (fun u : ℝ => (deltaU u) ^ 2) := by unfold deltaU; fun_prop
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable (μ := volume) _ _)
        (hc.intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h
  linarith

private lemma integral_binC_sq_0 (n : ℕ) : ∫ u in (0 : ℝ)..1, (binC n 0 u) ^ 2 = 1 / 3 := by
  have heq : (fun u : ℝ => (binC n 0 u) ^ 2) = fun u => u ^ 2 := by ext u; simp [binC]
  rw [heq]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := fun u _ => by
    have h := (hasDerivAt_pow 3 u).div_const 3
    exact h.congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow 2).intervalIntegrable (μ := volume) _ _)]
  norm_num

private lemma integral_binC_sq_n {n : ℕ} (hn : n ≠ 0) : ∫ u in (0 : ℝ)..1, (binC n n u) ^ 2 = 1 / 3 := by
  have heq : (fun u : ℝ => (binC n n u) ^ 2) = fun u => (1 - u) ^ 2 := by ext u; simp [binC, hn]
  rw [heq]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => -((1 - x) ^ 3) / 3) ((1 - u) ^ 2) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) u := by
      have hsub : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)
      exact hsub.congr_deriv (by norm_num)
    have h2 := ((hasDerivAt_pow 3 (1 - u)).comp u h1).neg.div_const 3
    exact h2.congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (((continuous_const.sub continuous_id).pow 2).intervalIntegrable (μ := volume) _ _)]
  norm_num

private lemma integral_binC_0_mul_n {n : ℕ} (hn : n ≠ 0) :
    ∫ u in (0 : ℝ)..1, binC n 0 u * binC n n u = 1 / 6 := by
  have heq : (fun u : ℝ => binC n 0 u * binC n n u) = fun u => u - u ^ 2 := by
    ext u; simp [binC, hn]; ring
  rw [heq]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3) (u - u ^ 2) u := fun u _ => by
    have h := ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 3 u).div_const 3)
    exact h.congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub (continuous_pow 2)).intervalIntegrable (μ := volume) _ _)]
  norm_num

private lemma integral_binC_0 (n : ℕ) : ∫ u in (0 : ℝ)..1, binC n 0 u = 1 / 2 := by
  have heq : (fun u : ℝ => binC n 0 u) = fun u => u := by ext u; simp [binC]
  rw [heq]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := fun u _ => by
    exact ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable (μ := volume) _ _)]
  norm_num

private lemma integral_binC_n {n : ℕ} (hn : n ≠ 0) : ∫ u in (0 : ℝ)..1, binC n n u = 1 / 2 := by
  have heq : (fun u : ℝ => binC n n u) = fun u => 1 - u := by ext u; simp [binC, hn]
  rw [heq]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - u) u := fun u _ => by
    exact ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_const.sub continuous_id).intervalIntegrable (μ := volume) _ _)]
  norm_num

/-! ### 9c. Exact `baseFullMat` Integral Decomposition & Master `leaf_lower_bound` -/

/-- Exact integral identity for the `μ`-weighted `c_i c_k` trace:
`12 * ∑_{i,k ≤ n} getMu sp (n + k - i) * ∫_0^1 c_i(u) c_k(u) du = computeTrWCNum sp`. -/
private lemma trWC_integral_eq (sp : LeafSpec) {h : ℕ} (hn : sp.n = 2 * h) (hn2 : 2 ≤ sp.n) (hnle : sp.n ≤ 500) :
    12 * ∑ i ∈ Finset.range (sp.n + 1), ∑ k ∈ Finset.range (sp.n + 1),
      (getMu sp (sp.n + k - i) : ℝ) * (∫ u in (0 : ℝ)..1, binC sp.n i u * binC sp.n k u) =
      (computeTrWCNum sp : ℝ) := by
  set n := sp.n
  have hn0 : n ≠ 0 := by omega
  have h12 : ∀ (i k : ℕ), i ≤ n → k ≤ n →
      12 * ∫ u in (0 : ℝ)..1, binC n i u * binC n k u =
        if (i = 0 ∧ k = 0) ∨ (i = n ∧ k = n) then 4
        else if (i = 0 ∧ k = n) ∨ (i = n ∧ k = 0) then 2
        else if i = 0 ∨ i = n ∨ k = 0 ∨ k = n then 6
        else 12 := by
    intro i k hi hk
    by_cases hi0 : i = 0 <;> by_cases hin : i = n <;> by_cases hk0 : k = 0 <;> by_cases hkn : k = n
    all_goals try omega
    · subst hi0; subst hk0
      have hsq : (fun u => binC n 0 u * binC n 0 u) = fun u => (binC n 0 u) ^ 2 := by ext u; ring
      rw [hsq, integral_binC_sq_0]; norm_num
    · subst hi0; subst hkn
      rw [integral_binC_0_mul_n hn0]; simp [hn0, Ne.symm hn0]; norm_num
    · subst hi0
      have hck : ∀ u, binC n k u = 1 := fun u => by unfold binC; simp [hk0, hkn]
      simp_rw [hck, mul_one]; rw [integral_binC_0]; simp [hk0, hkn]; norm_num
    · subst hin; subst hk0
      have hcomm : (fun u => binC n n u * binC n 0 u) = fun u => binC n 0 u * binC n n u := by ext u; ring
      rw [hcomm, integral_binC_0_mul_n hn0]; simp [hn0, Ne.symm hn0]; norm_num
    · subst hin; subst hkn
      have hsq : (fun u => binC n n u * binC n n u) = fun u => (binC n n u) ^ 2 := by ext u; ring
      rw [hsq, integral_binC_sq_n hn0]; simp [hn0]; norm_num
    · subst hin
      have hck : ∀ u, binC n k u = 1 := fun u => by unfold binC; simp [hk0, hkn]
      simp_rw [hck, mul_one]; rw [integral_binC_n hn0]; simp [hn0, hk0, hkn]; norm_num
    · subst hk0
      have hci : ∀ u, binC n i u = 1 := fun u => by unfold binC; simp [hi0, hin]
      simp_rw [hci, one_mul]; rw [integral_binC_0]; simp [hi0, hin]; norm_num
    · subst hkn
      have hci : ∀ u, binC n i u = 1 := fun u => by unfold binC; simp [hi0, hin]
      simp_rw [hci, one_mul]; rw [integral_binC_n hn0]; simp [hi0, hin]; norm_num
    · have hci : ∀ u, binC n i u = 1 := fun u => by unfold binC; simp [hi0, hin]
      have hck : ∀ u, binC n k u = 1 := fun u => by unfold binC; simp [hk0, hkn]
      simp_rw [hci, hck, one_mul]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      simp [hi0, hin, hk0, hkn]
  -- Group the double sum over `(i, k)` by lag `d = (k : ℤ) - (i : ℤ) ∈ [-n, n]`!
  rw [Finset.mul_sum]
  have hpush : ∑ i ∈ Finset.range (n + 1), 12 * ∑ k ∈ Finset.range (n + 1),
      (getMu sp (n + k - i) : ℝ) * (∫ u in (0 : ℝ)..1, binC n i u * binC n k u) =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (getMu sp (n + k - i) : ℝ) *
          (if (i = 0 ∧ k = 0) ∨ (i = n ∧ k = n) then (4 : ℝ)
           else if (i = 0 ∧ k = n) ∨ (i = n ∧ k = 0) then 2
           else if i = 0 ∨ i = n ∨ k = 0 ∨ k = n then 6
           else 12) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hi hk
    rw [← h12 i k (by omega) (by omega)]; ring
  rw [hpush]
  -- Split by `i = k`, `i < k` (`d = k - i ∈ 1..n`), and `k < i` (`d = i - k ∈ 1..n`)
  have hdiag : ∑ i ∈ Finset.range (n + 1),
      (getMu sp (n + i - i) : ℝ) *
        (if (i = 0 ∧ i = 0) ∨ (i = n ∧ i = n) then (4 : ℝ)
         else if (i = 0 ∧ i = n) ∨ (i = n ∧ i = 0) then 2
         else if i = 0 ∨ i = n ∨ i = 0 ∨ i = n then 6
         else 12) =
      (6 * (n : ℝ) - 2) * (2 * (getMu sp n : ℝ)) := by
    have hsplit : Finset.range (n + 1) = insert 0 (insert n (Finset.Ico 1 n)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp [Ne.symm hn0]), Finset.sum_insert (by simp)]
    have hmid : ∑ x ∈ Finset.Ico 1 n, (getMu sp (n + x - x) : ℝ) *
        (if (x = 0 ∧ x = 0) ∨ (x = n ∧ x = n) then (4 : ℝ)
         else if (x = 0 ∧ x = n) ∨ (x = n ∧ x = 0) then 2
         else if x = 0 ∨ x = n ∨ x = 0 ∨ x = n then 6
         else 12) = 12 * ((n - 1 : ℕ) : ℝ) * (getMu sp n : ℝ) := by
      have hcongr : ∀ x ∈ Finset.Ico 1 n, (getMu sp (n + x - x) : ℝ) *
          (if (x = 0 ∧ x = 0) ∨ (x = n ∧ x = n) then (4 : ℝ)
           else if (x = 0 ∧ x = n) ∨ (x = n ∧ x = 0) then 2
           else if x = 0 ∨ x = n ∨ x = 0 ∨ x = n then 6
           else 12) = 12 * (getMu sp n : ℝ) := by
        intro x hx; simp only [Finset.mem_Ico] at hx
        have hsub : n + x - x = n := by omega
        rw [hsub]; simp [show x ≠ 0 by omega, show x ≠ n by omega]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    rw [hmid]
    have hsubn : n + n - n = n := by omega
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    simp only [Nat.add_zero, Nat.sub_zero, hsubn, hn1, and_self, true_or, or_true, ↓reduceIte]; ring
  have hpos_d : ∀ (d : ℕ), 1 ≤ d → d < n →
      ∑ i ∈ Finset.range (n + 1 - d),
        ((getMu sp (n + (i + d) - i) : ℝ) *
          (if (i = 0 ∧ i + d = 0) ∨ (i = n ∧ i + d = n) then (4 : ℝ)
           else if (i = 0 ∧ i + d = n) ∨ (i = n ∧ i + d = 0) then 2
           else if i = 0 ∨ i = n ∨ i + d = 0 ∨ i + d = n then 6
           else 12) +
         (getMu sp (n + i - (i + d)) : ℝ) *
          (if (i + d = 0 ∧ i = 0) ∨ (i + d = n ∧ i = n) then (4 : ℝ)
           else if (i + d = 0 ∧ i = n) ∨ (i + d = n ∧ i = 0) then 2
           else if i + d = 0 ∨ i + d = n ∨ i = 0 ∨ i = n then 6
           else 12)) =
      12 * ((n - d : ℕ) : ℝ) * (smu sp d : ℝ) := by
    intro d hd1 hdn
    have hsplit : Finset.range (n + 1 - d) = insert 0 (insert (n - d) (Finset.Ico 1 (n - d))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have hmid : ∑ i ∈ Finset.Ico 1 (n - d),
        ((getMu sp (n + (i + d) - i) : ℝ) *
          (if (i = 0 ∧ i + d = 0) ∨ (i = n ∧ i + d = n) then (4 : ℝ)
           else if (i = 0 ∧ i + d = n) ∨ (i = n ∧ i + d = 0) then 2
           else if i = 0 ∨ i = n ∨ i + d = 0 ∨ i + d = n then 6
           else 12) +
         (getMu sp (n + i - (i + d)) : ℝ) *
          (if (i + d = 0 ∧ i = 0) ∨ (i + d = n ∧ i = n) then (4 : ℝ)
           else if (i + d = 0 ∧ i = n) ∨ (i + d = n ∧ i = 0) then 2
           else if i + d = 0 ∨ i + d = n ∨ i = 0 ∨ i = n then 6
           else 12)) =
        12 * ((n - d - 1 : ℕ) : ℝ) * (smu sp d : ℝ) := by
      have hcongr : ∀ i ∈ Finset.Ico 1 (n - d),
          ((getMu sp (n + (i + d) - i) : ℝ) *
            (if (i = 0 ∧ i + d = 0) ∨ (i = n ∧ i + d = n) then (4 : ℝ)
             else if (i = 0 ∧ i + d = n) ∨ (i = n ∧ i + d = 0) then 2
             else if i = 0 ∨ i = n ∨ i + d = 0 ∨ i + d = n then 6
             else 12) +
           (getMu sp (n + i - (i + d)) : ℝ) *
            (if (i + d = 0 ∧ i = 0) ∨ (i + d = n ∧ i = n) then (4 : ℝ)
             else if (i + d = 0 ∧ i = n) ∨ (i + d = n ∧ i = 0) then 2
             else if i + d = 0 ∨ i + d = n ∨ i = 0 ∨ i = n then 6
             else 12)) = 12 * (smu sp d : ℝ) := by
        intro i hi; simp only [Finset.mem_Ico] at hi
        have e1 : n + (i + d) - i = n + d := by omega
        have e2 : n + i - (i + d) = n - d := by omega
        rw [e1, e2]
        simp only [show i ≠ 0 by omega, show i ≠ n by omega, show i + d ≠ 0 by omega,
          show i + d ≠ n by omega, and_false, or_self, ↓reduceIte]
        unfold smu; push_cast; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    rw [hmid]
    have e01 : n + (0 + d) - 0 = n + d := by omega
    have e02 : n + 0 - (0 + d) = n - d := by omega
    have en1 : n + (n - d + d) - (n - d) = n + d := by omega
    have en2 : n + (n - d) - (n - d + d) = n - d := by omega
    rw [e01, e02, en1, en2]
    simp only [zero_add, show d ≠ 0 by omega, show d ≠ n by omega, show n - d ≠ 0 by omega,
      show n - d ≠ n by omega, show n - d + d = n by omega, and_true, and_false,
      false_and, true_or, or_true, or_false, ↓reduceIte]
    have hnd1 : ((n - d - 1 : ℕ) : ℝ) = ((n - d : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n - d)]; simp
    rw [hnd1]; unfold smu; push_cast; ring
  -- Re-index double sum `(i, k)` into `i = k`, `1 ≤ d < n`, and `d = n`
  let F : ℕ → ℕ → ℝ := fun i k =>
    (getMu sp (n + k - i) : ℝ) *
      (if (i = 0 ∧ k = 0) ∨ (i = n ∧ k = n) then (4 : ℝ)
       else if (i = 0 ∧ k = n) ∨ (i = n ∧ k = 0) then 2
       else if i = 0 ∨ i = n ∨ k = 0 ∨ k = n then 6
       else 12)
  have hdecomp : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), F i k =
      (∑ i ∈ Finset.range (n + 1), F i i) +
      (F 0 n + F n 0) +
      ∑ k ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (n + 1 - (k + 1)), (F i (i + (k + 1)) + F (i + (k + 1)) i) := by
    have h1 : ∀ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), F i k =
        F i i + (∑ k ∈ Finset.Ioo i (n + 1), F i k) + (∑ k ∈ Finset.range i, F i k) := by
      intro i hi; simp only [Finset.mem_range] at hi
      have hun : Finset.range (n + 1) = insert i (Finset.Ioo i (n + 1) ∪ Finset.range i) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]; omega
      have hdisj : Disjoint (Finset.Ioo i (n + 1)) (Finset.range i) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Ioo, Finset.mem_range] at hk1 hk2; omega
      have hni : i ∉ Finset.Ioo i (n + 1) ∪ Finset.range i := by simp
      rw [hun, Finset.sum_insert hni, Finset.sum_union hdisj]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hup : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.Ioo i (n + 1), F i k =
        F 0 n + ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (n + 1 - d), F i (i + d) := by
      have hbij : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.Ioo i (n + 1), F i k =
          ∑ d ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (n + 1 - d), F i (i + d) := by
        -- Both sides sum `F i k` over `{ (i, k) | i < k ≤ n }`
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo, Finset.mem_Icc] at hp ⊢
          omega
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp1 hp2
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases p1 with ⟨i1, k1⟩; rcases p2 with ⟨i2, k2⟩
          simp only at hp1 hp2 heq
          have : i1 = i2 := heq.2
          have : k1 = k2 := by omega
          subst_vars; rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
          refine ⟨⟨q.2, q.2 + q.1⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]; omega
          · ext <;> simp
        · intro p hp
          rcases p with ⟨i, k⟩
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp
          dsimp only; congr 1; omega
      have hsp : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hbij, hsp, Finset.sum_insert (by simp)]
      have h1' : n + 1 - n = 1 := by omega
      rw [h1', Finset.sum_range_one]; simp
    have hlo : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range i, F i k =
        F n 0 + ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (n + 1 - d), F (i + d) i := by
      have hbij : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range i, F i k =
          ∑ d ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range (n + 1 - d), F (i + d) i := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
          omega
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases p1 with ⟨i1, k1⟩; rcases p2 with ⟨i2, k2⟩
          simp only at hp1 hp2 heq
          have : k1 = k2 := heq.2
          have : i1 = i2 := by omega
          subst_vars; rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
          refine ⟨⟨q.2 + q.1, q.2⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · ext <;> simp
        · intro p hp
          rcases p with ⟨i, k⟩
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          dsimp only; congr 1; omega
      have hsp : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hbij, hsp, Finset.sum_insert (by simp)]
      have h1' : n + 1 - n = 1 := by omega
      rw [h1', Finset.sum_range_one]; simp
    have hshift_d : ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (n + 1 - d), (F i (i + d) + F (i + d) i) =
        ∑ k ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (n + 1 - (k + 1)), (F i (i + (k + 1)) + F (i + (k + 1)) i) := by
      refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Ico, Finset.mem_range] at hd ⊢; omega
      · intro d1 hd1 d2 hd2 heq; simp only [Finset.mem_Ico] at hd1 hd2; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd; simp only [Finset.mem_Ico] at hd
        have hd1 : d - 1 + 1 = d := by omega
        rw [hd1]
    rw [hup, hlo]
    simp_rw [Finset.sum_add_distrib] at hshift_d ⊢
    linarith
  change ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), F i k = _
  rw [hdecomp]
  have h0n : F 0 n + F n 0 = 2 * ((getMu sp (2 * n) : ℝ) + (getMu sp 0 : ℝ)) := by
    dsimp [F]
    have e1 : n + n = 2 * n := by omega
    have e2 : n - n = 0 := by omega
    rw [e1, e2]; simp [hn0, Ne.symm hn0]; ring
  have hmid_d : ∑ k ∈ Finset.range (n - 1), ∑ i ∈ Finset.range (n + 1 - (k + 1)), (F i (i + (k + 1)) + F (i + (k + 1)) i) =
      ∑ k ∈ Finset.range (n - 1), 12 * ((n - (k + 1) : ℕ) : ℝ) * (smu sp (k + 1) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    exact hpos_d (k + 1) (by omega) (by omega)
  rw [hdiag, h0n, hmid_d]
  unfold computeTrWCNum
  dsimp only []
  rw [sumIntBounded_eq_sum (n - 1) _ (by omega)]
  push_cast
  simp only [Int.ofNat_eq_natCast]
  push_cast
  ring

/-- Pointwise algebraic expansion of `quadSum (n + 3) (baseFullMat sp) (v u)` for `u ∈ [0, 1]`. -/
private lemma baseFullMat_pt_decomp {N : ℕ} (hN : 1 ≤ N)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card) (sp : LeafSpec) (hn2 : 2 ≤ sp.n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let n := sp.n
    let v : ℕ → ℝ := fun a => if a = 0 then 1 else if a = 1 then deltaU u else binZ N n A B (a - 2) u
    quadSum (n + 3) (baseFullMat sp) v =
      48 * (n : ℝ) ^ 4 * (sp.g0Nat : ℝ)
      + 48 * (n : ℝ) ^ 4 * (sp.g2Nat : ℝ) * (deltaU u) ^ 2
      - 48 * (n : ℝ) ^ 4 * (sp.betInt : ℝ) * binH N n A B u
      + 48 * (n : ℝ) ^ 4 * (sp.alpNat : ℝ) * (binH N n A B u) ^ 2
      + 4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
          ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2)
      + 48 * (n : ℝ) ^ 4 * ∑ i ∈ Finset.range (n + 1),
          ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (binZ N n A B i u) ^ 2
      + 96 * (n : ℝ) ^ 3 * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (getMu sp (n + k - i) : ℝ) * (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u) := by
  intro n v
  have hn0 : n ≠ 0 := by omega
  have hsumZ : ∑ i ∈ Finset.range (n + 1), binZ N n A B i u = 0 :=
    sum_binZ_eq_zero hN hn2 hdisj hunion hcard hu.1 hu.2
  have hbinH : ∑ i ∈ Finset.range (n + 1), (2 * (i : ℝ) - (n : ℝ)) * binZ N n A B i u =
      -((n : ℝ) ^ 2 / 2) * binH N n A B u := by
    unfold binH wNode
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hsp3 : ∀ f : ℕ → ℝ, ∑ a ∈ Finset.range (n + 3), f a = f 0 + f 1 + ∑ i ∈ Finset.range (n + 1), f (2 + i) := by
    intro f
    rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ',
        show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ']
    have hsh : ∑ k ∈ Finset.range (n + 1), f (k + 1 + 1) = ∑ k ∈ Finset.range (n + 1), f (2 + k) :=
      Finset.sum_congr rfl fun k _ => by congr 1; omega
    rw [hsh]; ring
  unfold quadSum
  rw [hsp3]; simp_rw [hsp3]
  have h00 : (baseFullMat sp 0 0 : ℝ) * v 0 * v 0 = 48 * (n : ℝ) ^ 4 * (sp.g0Nat : ℝ) := by
    unfold baseFullMat; dsimp [v]; simp only [mul_one]; push_cast; ring
  have h11 : (baseFullMat sp 1 1 : ℝ) * v 1 * v 1 = 48 * (n : ℝ) ^ 4 * (sp.g2Nat : ℝ) * (deltaU u) ^ 2 := by
    unfold baseFullMat; dsimp [v]; simp; ring
  have h01 : (baseFullMat sp 0 1 : ℝ) * v 0 * v 1 = 0 := by simp [baseFullMat]
  have h10 : (baseFullMat sp 1 0 : ℝ) * v 1 * v 0 = 0 := by simp [baseFullMat]
  have hnu0 : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      ((getNu sp (if i ≤ n - i then i else n - i) : ℝ) + (getNu sp (if j ≤ n - j then j else n - j) : ℝ)) *
        binZ N n A B i u * binZ N n A B j u = 0 := by
    have h1 : ∀ i, ∑ j ∈ Finset.range (n + 1),
        ((getNu sp (if i ≤ n - i then i else n - i) : ℝ) + (getNu sp (if j ≤ n - j then j else n - j) : ℝ)) *
          binZ N n A B i u * binZ N n A B j u =
        (getNu sp (if i ≤ n - i then i else n - i) : ℝ) * binZ N n A B i u * (∑ j ∈ Finset.range (n + 1), binZ N n A B j u) +
        binZ N n A B i u * (∑ j ∈ Finset.range (n + 1), (getNu sp (if j ≤ n - j then j else n - j) : ℝ) * binZ N n A B j u) := by
      intro i; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1, hsumZ, mul_zero, zero_add, ← Finset.sum_mul, hsumZ, zero_mul]
  have h4fg : ∀ i ≤ n, ∀ k ≤ n,
      4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u =
        binC n k u * binZ N n A B i u - binC n i u * binZ N n A B k u - binZ N n A B i u * binZ N n A B k u := by
    intro i hi k hk
    have hsi := binF_add_binG_eq_binC hN hn2 hdisj hunion hi hu.1 hu.2
    have hsk := binF_add_binG_eq_binC hN hn2 hdisj hunion hk hu.1 hu.2
    rw [← hsi, ← hsk]; unfold binZ; ring
  have hmu_sum : 96 * (n : ℝ) ^ 3 * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (getMu sp (n + k - i) : ℝ) * (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u) =
      (∑ i ∈ Finset.range (n + 1), 48 * (n : ℝ) ^ 3 * (tFull sp i : ℝ) * binZ N n A B i u) +
      (∑ i ∈ Finset.range (n + 1), 96 * (n : ℝ) ^ 3 * ((dmuPos sp (n - i) : ℝ) + (dmuPos sp i : ℝ)) * deltaU u * binZ N n A B i u) -
      (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        48 * (n : ℝ) ^ 3 * (smu sp (absDiffNat i k) : ℝ) * binZ N n A B i u * binZ N n A B k u) := by
    have hsub : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (getMu sp (n + k - i) : ℝ) * (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u) =
        (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (getMu sp (n + k - i) : ℝ) * (binC n k u * binZ N n A B i u - binC n i u * binZ N n A B k u)) -
        (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (getMu sp (n + k - i) : ℝ) * (binZ N n A B i u * binZ N n A B k u)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hi hk
      rw [h4fg i (by omega) k (by omega)]; ring
    rw [hsub, mul_sub]
    have hzz_eq : 96 * (n : ℝ) ^ 3 * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (getMu sp (n + k - i) : ℝ) * (binZ N n A B i u * binZ N n A B k u) =
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          48 * (n : ℝ) ^ 3 * (smu sp (absDiffNat i k) : ℝ) * binZ N n A B i u * binZ N n A B k u := by
      have hswap : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (getMu sp (n + k - i) : ℝ) * (binZ N n A B i u * binZ N n A B k u) =
          ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (getMu sp (n + i - k) : ℝ) * (binZ N n A B i u * binZ N n A B k u) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      have havg : 2 * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (getMu sp (n + k - i) : ℝ) * (binZ N n A B i u * binZ N n A B k u) =
          ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (smu sp (absDiffNat i k) : ℝ) * (binZ N n A B i u * binZ N n A B k u) := by
        have h2 := congrArg (fun x => (∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (getMu sp (n + k - i) : ℝ) * (binZ N n A B i u * binZ N n A B k u)) + x) hswap
        rw [← two_mul, ← Finset.sum_add_distrib] at h2
        rw [h2]; refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_range] at hi hk
        unfold smu absDiffNat
        split_ifs with hle
        · have e1 : n + k - i = n + (k - i) := by omega
          have e2 : n + i - k = n - (k - i) := by omega
          rw [e1, e2]; push_cast; ring
        · have e1 : n + k - i = n - (i - k) := by omega
          have e2 : n + i - k = n + (i - k) := by omega
          rw [e1, e2]; push_cast; ring
      rw [show 96 * (n : ℝ) ^ 3 = 48 * (n : ℝ) ^ 3 * 2 by ring, mul_assoc, havg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hcz_eq : 96 * (n : ℝ) ^ 3 * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (getMu sp (n + k - i) : ℝ) * (binC n k u * binZ N n A B i u - binC n i u * binZ N n A B k u) =
        (∑ i ∈ Finset.range (n + 1), 48 * (n : ℝ) ^ 3 * (tFull sp i : ℝ) * binZ N n A B i u) +
        (∑ i ∈ Finset.range (n + 1), 96 * (n : ℝ) ^ 3 * ((dmuPos sp (n - i) : ℝ) + (dmuPos sp i : ℝ)) * deltaU u * binZ N n A B i u) := by
      have hswap : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (getMu sp (n + k - i) : ℝ) * (binC n i u * binZ N n A B k u) =
          ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (getMu sp (n + i - k) : ℝ) * (binC n k u * binZ N n A B i u) := by
        rw [Finset.sum_comm]
      have hcomb : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (getMu sp (n + k - i) : ℝ) * (binC n k u * binZ N n A B i u - binC n i u * binZ N n A B k u) =
          ∑ i ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (n + 1),
            ((getMu sp (n + k - i) : ℝ) - (getMu sp (n + i - k) : ℝ)) * binC n k u) * binZ N n A B i u := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hswap]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hcomb, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have hinner : ∑ k ∈ Finset.range (n + 1), ((getMu sp (n + k - i) : ℝ) - (getMu sp (n + i - k) : ℝ)) * binC n k u =
          (1 / 2 : ℝ) * (tFull sp i : ℝ) + ((dmuPos sp (n - i) : ℝ) + (dmuPos sp i : ℝ)) * deltaU u := by
        have hsp_k : Finset.range (n + 1) = insert 0 (insert n (Finset.Ico 1 n)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have ht_eq' : (tFull sp i : ℝ) =
            ((getMu sp (n - i) : ℝ) - (getMu sp (n + i) : ℝ)) +
            ((getMu sp (2 * n - i) : ℝ) - (getMu sp i : ℝ)) +
            2 * ∑ k ∈ Finset.Ico 1 n, ((getMu sp (n + k - i) : ℝ) - (getMu sp (n + i - k) : ℝ)) := by
          unfold tFull; dsimp only []; push_cast; rfl
        rw [hsp_k, Finset.sum_insert (by simp [Ne.symm hn0]), Finset.sum_insert (by simp)]
        have hc0 : binC n 0 u = 1 / 2 - deltaU u := by unfold binC deltaU; simp
        have hcn : binC n n u = 1 / 2 + deltaU u := by unfold binC deltaU; simp [hn0]; ring
        have hcmid : ∑ k ∈ Finset.Ico 1 n, ((getMu sp (n + k - i) : ℝ) - (getMu sp (n + i - k) : ℝ)) * binC n k u =
            ∑ k ∈ Finset.Ico 1 n, ((getMu sp (n + k - i) : ℝ) - (getMu sp (n + i - k) : ℝ)) :=
          Finset.sum_congr rfl fun k hk => by
            simp only [Finset.mem_Ico] at hk
            unfold binC; simp [show k ≠ 0 by omega, show k ≠ n by omega]
        rw [hc0, hcn, hcmid, ht_eq']
        unfold dmuPos
        have e1 : n + 0 - i = n - i := by omega
        have e2 : n + i - 0 = n + i := by omega
        have e3 : n + n - i = 2 * n - i := by omega
        have e4 : n + i - n = i := by omega
        have e5 : n + (n - i) = 2 * n - i := by omega
        have e6 : n - (n - i) = i := by omega
        rw [e1, e2, e3, e4, e5, e6]; push_cast; ring
      rw [hinner]; ring
    rw [hcz_eq, hzz_eq]
  have h0i : ∑ i ∈ Finset.range (n + 1), (baseFullMat sp 0 (2 + i) : ℝ) * v 0 * v (2 + i) =
      (∑ i ∈ Finset.range (n + 1), 24 * (n : ℝ) ^ 3 * (tFull sp i : ℝ) * binZ N n A B i u)
      - 24 * (n : ℝ) ^ 4 * (sp.betInt : ℝ) * binH N n A B u := by
    have h1 : ∀ i, (baseFullMat sp 0 (2 + i) : ℝ) * v 0 * v (2 + i) =
        24 * (n : ℝ) ^ 3 * (tFull sp i : ℝ) * binZ N n A B i u +
        48 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * ((2 * (i : ℝ) - (n : ℝ)) * binZ N n A B i u) := by
      intro i; unfold baseFullMat; dsimp [v]
      simp only [show ¬(2 + i = 0) by omega, show ¬(2 + i = 1) by omega,
        show 2 ≤ 2 + i by omega, Nat.add_sub_cancel_left, and_true, and_false, ↓reduceIte]
      push_cast; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hbinH]; ring
  have hi0 : ∑ i ∈ Finset.range (n + 1), (baseFullMat sp (2 + i) 0 : ℝ) * v (2 + i) * v 0 =
      (∑ i ∈ Finset.range (n + 1), 24 * (n : ℝ) ^ 3 * (tFull sp i : ℝ) * binZ N n A B i u)
      - 24 * (n : ℝ) ^ 4 * (sp.betInt : ℝ) * binH N n A B u := by
    rw [← h0i]; refine Finset.sum_congr rfl fun i _ => by rw [baseFullMat_sym]; ring
  have h1i : ∑ i ∈ Finset.range (n + 1), (baseFullMat sp 1 (2 + i) : ℝ) * v 1 * v (2 + i) =
      ∑ i ∈ Finset.range (n + 1), 48 * (n : ℝ) ^ 3 * ((dmuPos sp (n - i) : ℝ) + (dmuPos sp i : ℝ)) * deltaU u * binZ N n A B i u := by
    have h1 : ∀ i, (baseFullMat sp 1 (2 + i) : ℝ) * v 1 * v (2 + i) =
        48 * (n : ℝ) ^ 3 * ((dmuPos sp (n - i) : ℝ) + (dmuPos sp i : ℝ)) * deltaU u * binZ N n A B i u +
        48 * (n : ℝ) ^ 4 * (sp.s1Int : ℝ) * deltaU u * binZ N n A B i u := by
      intro i; unfold baseFullMat; dsimp [v]
      simp only [show ¬(2 + i = 0) by omega, show ¬(2 + i = 1) by omega,
        show 2 ≤ 2 + i by omega, Nat.add_sub_cancel_left, and_true, and_false, ↓reduceIte]
      push_cast; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsumZ, mul_zero, add_zero]
  have hi1 : ∑ i ∈ Finset.range (n + 1), (baseFullMat sp (2 + i) 1 : ℝ) * v (2 + i) * v 1 =
      ∑ i ∈ Finset.range (n + 1), 48 * (n : ℝ) ^ 3 * ((dmuPos sp (n - i) : ℝ) + (dmuPos sp i : ℝ)) * deltaU u * binZ N n A B i u := by
    rw [← h1i]; refine Finset.sum_congr rfl fun i _ => by rw [baseFullMat_sym]; ring
  have hij : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (baseFullMat sp (2 + i) (2 + j) : ℝ) * v (2 + i) * v (2 + j) =
      48 * (n : ℝ) ^ 4 * (sp.alpNat : ℝ) * (binH N n A B u) ^ 2
      + 4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
          ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2)
      + 48 * (n : ℝ) ^ 4 * ∑ i ∈ Finset.range (n + 1),
          ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (binZ N n A B i u) ^ 2
      - ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          48 * (n : ℝ) ^ 3 * (smu sp (absDiffNat i j) : ℝ) * binZ N n A B i u * binZ N n A B j u := by
    have hterm : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
        (baseFullMat sp (2 + i) (2 + j) : ℝ) * v (2 + i) * v (2 + j) =
          24 * (n : ℝ) ^ 4 * (((getNu sp (if i ≤ n - i then i else n - i) : ℝ) +
            (getNu sp (if j ≤ n - j then j else n - j) : ℝ)) * binZ N n A B i u * binZ N n A B j u)
          + 192 * (sp.alpNat : ℝ) * (((2 * (i : ℝ) - (n : ℝ)) * binZ N n A B i u) *
            ((2 * (j : ℝ) - (n : ℝ)) * binZ N n A B j u))
          - 48 * (n : ℝ) ^ 3 * (smu sp (absDiffNat i j) : ℝ) * binZ N n A B i u * binZ N n A B j u
          + (if i = j then 48 * (n : ℝ) ^ 4 * ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (binZ N n A B i u) ^ 2 else 0)
          + (if i = j ∨ (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0) then 4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * binZ N n A B i u * binZ N n A B j u else 0) := by
      intro i _ j _
      unfold baseFullMat; dsimp [v]
      simp only [show ¬(2 + i = 0) by omega, show ¬(2 + i = 1) by omega,
        show ¬(2 + j = 0) by omega, show ¬(2 + j = 1) by omega,
        show 2 ≤ 2 + i by omega, show 2 ≤ 2 + j by omega,
        Nat.add_sub_cancel_left, and_true, and_false, ↓reduceIte]
      by_cases heq : i = j
      · subst heq; simp; ring
      · by_cases hcor : (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0)
        · rcases hcor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [n, heq] <;> ring
        · have hcor' : ¬((i = 0 ∧ j = sp.n) ∨ (i = sp.n ∧ j = 0)) := hcor
          simp only [heq, hcor, hcor', or_self, ↓reduceIte]; push_cast; ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hpull_nu : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        24 * (n : ℝ) ^ 4 * (((getNu sp (if i ≤ n - i then i else n - i) : ℝ) +
          (getNu sp (if j ≤ n - j then j else n - j) : ℝ)) * binZ N n A B i u * binZ N n A B j u) = 0 := by
      simp_rw [← Finset.mul_sum]; rw [hnu0, mul_zero]
    have hpull_alp : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        192 * (sp.alpNat : ℝ) * (((2 * (i : ℝ) - (n : ℝ)) * binZ N n A B i u) *
          ((2 * (j : ℝ) - (n : ℝ)) * binZ N n A B j u)) =
        192 * (sp.alpNat : ℝ) * (((n : ℝ) ^ 4 / 4) * (binH N n A B u) ^ 2) := by
      simp_rw [← Finset.mul_sum]; rw [hbinH, ← Finset.sum_mul, hbinH]; ring
    rw [hpull_nu, hpull_alp]
    have hlam_sum : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (if i = j then 48 * (n : ℝ) ^ 4 * ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (binZ N n A B i u) ^ 2 else 0) =
        48 * (n : ℝ) ^ 4 * ∑ i ∈ Finset.range (n + 1),
          ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (binZ N n A B i u) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hi hnot
    have hwrap_sum : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (if i = j ∨ (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0) then
          4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * binZ N n A B i u * binZ N n A B j u else 0) =
        4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
          ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2) := by
      have hsp : Finset.range (n + 1) = insert 0 (insert n (Finset.Ico 1 n)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hni0 : (0 : ℕ) ∉ insert n (Finset.Ico 1 n) := by simp [Ne.symm hn0]
      have hnin : n ∉ Finset.Ico 1 n := by simp
      rw [hsp, Finset.sum_insert hni0, Finset.sum_insert hnin]
      have h0 : ∑ j ∈ insert 0 (insert n (Finset.Ico 1 n)),
          (if 0 = j ∨ (0 = 0 ∧ j = n) ∨ (0 = n ∧ j = 0) then
            4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * binZ N n A B 0 u * binZ N n A B j u else 0) =
          4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * ((binZ N n A B 0 u) ^ 2 + binZ N n A B 0 u * binZ N n A B n u) := by
        rw [Finset.sum_insert hni0, Finset.sum_insert hnin]
        have hm : ∑ j ∈ Finset.Ico 1 n, (if 0 = j ∨ (0 = 0 ∧ j = n) ∨ (0 = n ∧ j = 0) then
            4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * binZ N n A B 0 u * binZ N n A B j u else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_Ico] at hj; simp [show 0 ≠ j by omega, show j ≠ 0 by omega, show j ≠ n by omega]
        rw [hm]; simp; ring
      have hn' : ∑ j ∈ insert 0 (insert n (Finset.Ico 1 n)),
          (if n = j ∨ (n = 0 ∧ j = n) ∨ (n = n ∧ j = 0) then
            4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * binZ N n A B n u * binZ N n A B j u else 0) =
          4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * (binZ N n A B n u * binZ N n A B 0 u + (binZ N n A B n u) ^ 2) := by
        rw [Finset.sum_insert hni0, Finset.sum_insert hnin]
        have hm : ∑ j ∈ Finset.Ico 1 n, (if n = j ∨ (n = 0 ∧ j = n) ∨ (n = n ∧ j = 0) then
            4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * binZ N n A B n u * binZ N n A B j u else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          simp only [Finset.mem_Ico] at hj; simp [show j ≠ 0 by omega, show j ≠ n by omega, show n ≠ j by omega]
        rw [hm]; simp; ring
      have hmid : ∑ i ∈ Finset.Ico 1 n, ∑ j ∈ insert 0 (insert n (Finset.Ico 1 n)),
          (if i = j ∨ (i = 0 ∧ j = n) ∨ (i = n ∧ j = 0) then
            4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * binZ N n A B i u * binZ N n A B j u else 0) =
          4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_Ico] at hi
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hne; simp [Ne.symm hne, show i ≠ 0 by omega, show i ≠ n by omega]
        · intro hnot; exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_Ico.mpr hi))) hnot
      rw [h0, hn', hmid]; ring
    rw [hlam_sum, hwrap_sum]; ring
  have h2t : 2 * (∑ i ∈ Finset.range (n + 1), 24 * (n : ℝ) ^ 3 * (tFull sp i : ℝ) * binZ N n A B i u) =
      ∑ i ∈ Finset.range (n + 1), 48 * (n : ℝ) ^ 3 * (tFull sp i : ℝ) * binZ N n A B i u := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2d : 2 * (∑ i ∈ Finset.range (n + 1), 48 * (n : ℝ) ^ 3 * ((dmuPos sp (n - i) : ℝ) + (dmuPos sp i : ℝ)) * deltaU u * binZ N n A B i u) =
      ∑ i ∈ Finset.range (n + 1), 96 * (n : ℝ) ^ 3 * ((dmuPos sp (n - i) : ℝ) + (dmuPos sp i : ℝ)) * deltaU u * binZ N n A B i u := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [Finset.sum_add_distrib]
  rw [h00, h11, h01, h10, h0i, hi0, h1i, hi1, hij, hmu_sum]
  linarith [h2t, h2d]

/-- Diagonal-slack `lam` integral upper bound extracted from `leaf_lower_bound`. -/
private lemma lam_integral_bound {N : ℕ} (hN : 1 ≤ N)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (sp : LeafSpec) {h : ℕ} (hn : sp.n = 2 * h) (hn2 : 2 ≤ sp.n) (hnle : sp.n ≤ 500) :
    let n := sp.n
    let lam0 := getLam sp 0
    let lamMid := getLam sp h
    let innerLamPairs := sumNatBounded16 (h - 1) (fun k => getLam sp (k + 1))
    let sumLamInner : ℕ := 2 * innerLamPairs + lamMid
    let e0 : ℕ := if lam0 < sp.thetaNat then sp.thetaNat - lam0 else 0
    let eMid : ℕ := if lamMid < sp.thetaNat then sp.thetaNat - lamMid else 0
    let ePairs : ℕ := sumNatBounded16 (h - 1) (fun k =>
      let lv := getLam sp (k + 1)
      if lv < sp.thetaNat then sp.thetaNat - lv else 0)
    let threeEth : ℤ := Int.ofNat (2 * e0 + 6 * ePairs + 3 * eMid)
    48 * (n : ℝ) ^ 4 * ∑ i ∈ Finset.range (n + 1),
      ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, (binZ N n A B i u) ^ 2) ≤
    32 * (n : ℝ) ^ 4 * (lam0 : ℝ) + 48 * (n : ℝ) ^ 4 * (sumLamInner : ℝ)
    + 16 * (n : ℝ) ^ 4 * (threeEth : ℝ)
    - 96 * (n : ℝ) ^ 5 * (sp.thetaNat : ℝ) * overlapLag N n A B 0 := by
  intro n lam0 lamMid innerLamPairs sumLamInner e0 eMid ePairs threeEth
  have hz2_eq : ∀ i ≤ n, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (binZ N n A B i u) ^ 2 = (binC n i u) ^ 2 - 4 * binF N n A i u * binG N n B i u := by
    intro i hi u hu
    have hs := binF_add_binG_eq_binC hN hn2 hdisj hunion hi hu.1 hu.2
    rw [← hs]; unfold binZ; ring
  have hterm_le : ∀ i ≤ n,
      ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, (binZ N n A B i u) ^ 2) ≤
      (((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) +
        ((if getLam sp (if i ≤ n - i then i else n - i) < sp.thetaNat
          then sp.thetaNat - getLam sp (if i ≤ n - i then i else n - i) else 0 : ℕ) : ℝ)) *
        (∫ u in (0 : ℝ)..1, (binC n i u) ^ 2)
      - (sp.thetaNat : ℝ) * (∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B i u) := by
    intro i hi
    set li := getLam sp (if i ≤ n - i then i else n - i)
    have hci : Continuous (binC n i) := by unfold binC; split_ifs <;> fun_prop
    have hfgc : Continuous (fun u => 4 * binF N n A i u * binG N n B i u) := by
      have hfi : Continuous (binF N n A i) := continuous_binF hN (by omega : 1 ≤ n) A i
      have hgi : Continuous (binG N n B i) := by unfold binG; exact continuous_binF hN (by omega : 1 ≤ n) B i
      fun_prop
    have hci2 : IntervalIntegrable (fun u => (binC n i u) ^ 2) volume 0 1 := (hci.pow 2).intervalIntegrable _ _
    have hint_z : ∫ u in (0 : ℝ)..1, (binZ N n A B i u) ^ 2 =
        (∫ u in (0 : ℝ)..1, (binC n i u) ^ 2) - ∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B i u := by
      rw [← intervalIntegral.integral_sub hci2 (hfgc.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun u hu => hz2_eq i hi u (by rwa [Set.uIcc_of_le (by norm_num)] at hu)
    rw [hint_z]
    have hfg_bd : 0 ≤ (∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B i u) ∧
        (∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B i u) ≤ ∫ u in (0 : ℝ)..1, (binC n i u) ^ 2 := by
      refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun u _ =>
          mul_nonneg (mul_nonneg (by norm_num) (binF_nonneg hN (by omega) A i u)) (binF_nonneg hN (by omega) B i u),
        intervalIntegral.integral_mono_on (by norm_num) (hfgc.intervalIntegrable _ _)
          ((hci.pow 2).intervalIntegrable _ _) fun u hu => ?_⟩
      have hz2 := hz2_eq i hi u hu
      nlinarith [sq_nonneg (binZ N n A B i u)]
    by_cases hlt : li < sp.thetaNat
    · simp only [hlt, ↓reduceIte]
      have hsub : ((sp.thetaNat - li : ℕ) : ℝ) = (sp.thetaNat : ℝ) - (li : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]
      rw [hsub]; nlinarith [hfg_bd.2]
    · simp only [hlt, ↓reduceIte, Nat.cast_zero, add_zero]
      have hge : (sp.thetaNat : ℝ) ≤ (li : ℝ) := by exact_mod_cast le_of_not_gt hlt
      nlinarith [hfg_bd.1]
  have hsum_le := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (n + 1)) =>
    hterm_le i (by simp only [Finset.mem_range] at hi; omega)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
  have hfg0 : ∑ i ∈ Finset.range (n + 1), ∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B i u =
      2 * (n : ℝ) * overlapLag N n A B 0 := by
    have h0 := sum_integral_binF_mul_binG_eq hN hn2 hunion (d := 0) (by omega) (by omega)
    simp only [neg_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i hi => ?_
    symm
    rw [Finset.sum_eq_single i]
    · simp; rfl
    · intro k _ hne; simp [show (k : ℤ) - (i : ℤ) ≠ 0 by omega]
    · intro hnot; exact absurd hi hnot
  have hsym_sum : ∀ (f : ℕ → ℕ),
      ∑ i ∈ Finset.range (n + 1), (f (if i ≤ n - i then i else n - i) : ℝ) * (∫ u in (0 : ℝ)..1, (binC n i u) ^ 2) =
        (2 / 3 : ℝ) * (f 0 : ℝ) + (2 * (∑ k ∈ Finset.range (h - 1), (f (k + 1) : ℝ)) + (f h : ℝ)) := by
    intro f
    have hsp : Finset.range (n + 1) = insert 0 (insert n (Finset.Ico 1 n)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    rw [integral_binC_sq_0, integral_binC_sq_n (by omega)]
    have hmid : ∑ i ∈ Finset.Ico 1 n, (f (if i ≤ n - i then i else n - i) : ℝ) * (∫ u in (0 : ℝ)..1, (binC n i u) ^ 2) =
        2 * (∑ k ∈ Finset.range (h - 1), (f (k + 1) : ℝ)) + (f h : ℝ) := by
      have h1 : ∀ i ∈ Finset.Ico 1 n, ∫ u in (0 : ℝ)..1, (binC n i u) ^ 2 = 1 := fun i hi => by
        simp only [Finset.mem_Ico] at hi
        have hc : (fun u => (binC n i u) ^ 2) = fun _ => 1 := by
          ext u; unfold binC; simp [show i ≠ 0 by omega, show i ≠ n by omega]
        rw [hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      rw [Finset.sum_congr rfl fun i hi => by rw [h1 i hi, mul_one]]
      have hsp2 : Finset.Ico 1 n = insert h (Finset.Ico 1 h ∪ Finset.Ioo h n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]; omega
      have hd : Disjoint (Finset.Ico 1 h) (Finset.Ioo h n) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico, Finset.mem_Ioo] at h1 h2; omega
      rw [hsp2, Finset.sum_insert (by simp), Finset.sum_union hd]
      have hL : ∑ i ∈ Finset.Ico 1 h, (f (if i ≤ n - i then i else n - i) : ℝ) =
          ∑ k ∈ Finset.range (h - 1), (f (k + 1) : ℝ) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_Ico] at hi1 hi2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ico] at hi
          have hle : i ≤ n - i := by omega
          have hsub : i - 1 + 1 = i := by omega
          simp [hle, hsub]
      have hR : ∑ i ∈ Finset.Ioo h n, (f (if i ≤ n - i then i else n - i) : ℝ) =
          ∑ k ∈ Finset.range (h - 1), (f (k + 1) : ℝ) := by
        refine Finset.sum_bij (fun i _ => n - i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Ioo, Finset.mem_range] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_Ioo] at hi1 hi2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨n - (k + 1), Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; simp only [Finset.mem_Ioo] at hi
          have hgt : ¬(i ≤ n - i) := by omega
          have hsub : n - i - 1 + 1 = n - i := by omega
          simp [hgt, hsub]
      rw [hL, hR]; simp [show h ≤ n - h by omega]; ring
    rw [hmid]; simp [show n ≠ 0 by omega]; ring
  have hlam_s := hsym_sum (fun k => getLam sp k)
  have he_s := hsym_sum (fun k => if getLam sp k < sp.thetaNat then sp.thetaNat - getLam sp k else 0)
  have hp1 : (innerLamPairs : ℝ) = ∑ k ∈ Finset.range (h - 1), (getLam sp (k + 1) : ℝ) := by
    dsimp [innerLamPairs]; rw [sumNatBounded16_eq_sum (h - 1) _ (by omega)]; push_cast; rfl
  have hp2 : (ePairs : ℝ) = ∑ k ∈ Finset.range (h - 1),
      ((if getLam sp (k + 1) < sp.thetaNat then sp.thetaNat - getLam sp (k + 1) else 0 : ℕ) : ℝ) := by
    dsimp [ePairs]; rw [sumNatBounded16_eq_sum (h - 1) _ (by omega)]; push_cast; rfl
  have hsplit_sum : ∑ i ∈ Finset.range (n + 1),
      (((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) +
        ((if getLam sp (if i ≤ n - i then i else n - i) < sp.thetaNat
          then sp.thetaNat - getLam sp (if i ≤ n - i then i else n - i) else 0 : ℕ) : ℝ)) *
        (∫ u in (0 : ℝ)..1, (binC n i u) ^ 2) =
      (2 / 3 : ℝ) * (lam0 : ℝ) + (sumLamInner : ℝ) + (1 / 3 : ℝ) * (threeEth : ℝ) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hlam_s, he_s, ← hp1, ← hp2]
    dsimp [sumLamInner, threeEth, lam0, lamMid, e0, eMid]
    push_cast; ring
  rw [hsplit_sum, hfg0] at hsum_le
  have hnn : 0 ≤ 48 * (n : ℝ) ^ 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum_le hnn]

/-- Overlap-lag `μ` upper bound extracted from `leaf_lower_bound`. -/
private lemma mu_overlap_bound {N : ℕ} (hN : 1 ≤ N)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (sp : LeafSpec) {h : ℕ} (hn : sp.n = 2 * h) (hn2 : 2 ≤ sp.n) (hnle : sp.n ≤ 500)
    (sumX sum6jX : ℕ)
    (hv4_mem : ∀ p ∈ sp.xLags, 0 < p.1 ∧ p.1 < sp.n ∧ 0 < p.2 ∧
      (p.2 : ℤ) ≤ getMu sp (sp.n + p.1) ∧ (p.2 : ℤ) ≤ getMu sp (sp.n - p.1))
    (hv4_nodup : (sp.xLags.map Prod.fst).Nodup)
    (hsumX_eq : sumX = (sp.xLags.map Prod.snd).sum)
    (hsum6j_eq : sum6jX = (sp.xLags.map fun (j, xq) => 6 * j * xq).sum)
    (hv4_slack : 2 * sum6jX ≤ sp.n * sp.thetaNat + 2 * (if getMu sp sp.n < 0 then (-getMu sp sp.n).toNat else 0))
    (hdenom_pos_nat : 4 * sumX < sumNatBounded32 (2 * sp.n + 1) (fun k =>
      let w : ℕ := if k == 0 || k == 2 * sp.n then 1 else 2
      let m := getMu sp k
      let p : ℕ := if 0 < m then m.toNat else 0
      w * p)) :
    let n := sp.n
    let twoNpos : ℕ := sumNatBounded32 (2 * n + 1) (fun k =>
      let w : ℕ := if k == 0 || k == 2 * n then 1 else 2
      let m := getMu sp k
      let p : ℕ := if 0 < m then m.toNat else 0
      w * p)
    let twoDenom : ℤ := Int.ofNat (twoNpos - 4 * sumX)
    let trWCNum := computeTrWCNum sp
    let Mval : ℝ := (MaxOverlap A B : ℝ) / (N : ℝ)
    96 * (n : ℝ) ^ 3 * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (getMu sp (n + k - i) : ℝ) * (∫ u in (0 : ℝ)..1, (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u))
    - 96 * (n : ℝ) ^ 5 * (sp.thetaNat : ℝ) * overlapLag N n A B 0 ≤
    96 * (n : ℝ) ^ 4 * (twoDenom : ℝ) * Mval - 8 * (n : ℝ) ^ 3 * (trWCNum : ℝ) := by
  intro n twoNpos twoDenom trWCNum Mval
  set mu0 := getMu sp n
  set negMu0 : ℕ := if mu0 < 0 then (-mu0).toNat else 0
  have hfg_int : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (getMu sp (n + k - i) : ℝ) * (∫ u in (0 : ℝ)..1, (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u)) =
      (∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (getMu sp ((n : ℤ) + d).toNat : ℝ) * (2 * (n : ℝ) * overlapLag N n A B (-d))) -
      (trWCNum : ℝ) / 12 := by
    have hsplit : ∀ i ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1),
        ∫ u in (0 : ℝ)..1, (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u) =
        (∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B k u) -
        (∫ u in (0 : ℝ)..1, binC n i u * binC n k u) := fun i _ k _ => by
      have hfi : Continuous (binF N n A i) := continuous_binF hN (by omega : 1 ≤ n) A i
      have hgk : Continuous (binG N n B k) := by unfold binG; exact continuous_binF hN (by omega : 1 ≤ n) B k
      have hci : Continuous (binC n i) := by unfold binC; split_ifs <;> fun_prop
      have hck : Continuous (binC n k) := by unfold binC; split_ifs <;> fun_prop
      exact intervalIntegral.integral_sub ((continuous_const.mul hfi |>.mul hgk).intervalIntegrable _ _)
        ((hci.mul hck).intervalIntegrable _ _)
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => by rw [hsplit i hi k hk, mul_sub]]
    simp_rw [Finset.sum_sub_distrib]
    have htr := trWC_integral_eq sp hn hn2 hnle
    have hlag : ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (getMu sp (n + k - i) : ℝ) * (∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B k u) =
        ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (getMu sp ((n : ℤ) + d).toNat : ℝ) * (2 * (n : ℝ) * overlapLag N n A B (-d)) := by
      have hgrp : ∀ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (getMu sp ((n : ℤ) + d).toNat : ℝ) * (2 * (n : ℝ) * overlapLag N n A B (-d)) =
          ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            if (k : ℤ) - (i : ℤ) = d then
              (getMu sp (n + k - i) : ℝ) * (∫ u in (0 : ℝ)..1, 4 * binF N n A i u * binG N n B k u)
            else 0 := by
        intro d hd; simp only [Finset.mem_Icc] at hd
        rw [← sum_integral_binF_mul_binG_eq hN hn2 hunion hd.1 hd.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_range] at hi hk
        split_ifs with heq
        · have hidx : ((n : ℤ) + d).toNat = n + k - i := by omega
          rw [hidx]
        · ring
      symm
      rw [Finset.sum_congr rfl hgrp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hi hk
      rw [Finset.sum_eq_single ((k : ℤ) - (i : ℤ))]
      · simp
      · intro d _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
    rw [hlag]; dsimp [trWCNum]; linarith
  rw [hfg_int]
  have hov_le : 2 * (∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (getMu sp ((n : ℤ) + d).toNat : ℝ) * overlapLag N n A B (-d)) -
      (n : ℝ) * (sp.thetaNat : ℝ) * overlapLag N n A B 0 ≤ (twoDenom : ℝ) * Mval := by
    have hreidx : ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (getMu sp ((n : ℤ) + d).toNat : ℝ) * overlapLag N n A B (-d) =
        ∑ k ∈ Finset.range (2 * n + 1),
          (getMu sp k : ℝ) * overlapLag N n A B ((n : ℤ) - (k : ℤ)) := by
      refine Finset.sum_bij (fun d _ => ((n : ℤ) + d).toNat) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Icc, Finset.mem_range] at hd ⊢; omega
      · intro d1 hd1 d2 hd2 heq; simp only [Finset.mem_Icc] at hd1 hd2; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨(k : ℤ) - (n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d hd; simp only [Finset.mem_Icc] at hd
        congr 2; omega
    rw [hreidx]
    have hv4_sub : (sp.xLags.map fun (j, xq) =>
        2 * (xq : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)) -
          6 * (j : ℝ) * overlapLag N n A B 0)).sum ≤ 0 := by
      have hle0 : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < n) →
          (l.map fun (j, xq) =>
            2 * (xq : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)) -
              6 * (j : ℝ) * overlapLag N n A B 0)).sum ≤ 0 := by
        intro l hl; induction l with
        | nil => simp
        | cons p rest ih =>
          rcases p with ⟨j, xq⟩
          have ⟨hj1, hjn⟩ := hl (j, xq) List.mem_cons_self
          have hsub6 := overlapLag_subadd_six hN hn2 hdisj hunion hj1 hjn
          have hnn : (0 : ℝ) ≤ 2 * (xq : ℝ) := by positivity
          simp only [List.map_cons, List.sum_cons]
          nlinarith [ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
      exact hle0 sp.xLags fun p hp => ⟨(hv4_mem p hp).1, (hv4_mem p hp).2.1⟩
    set xOf : ℕ → ℕ := fun j =>
      match sp.xLags.find? (fun p => p.1 == j) with
      | some p => p.2
      | none => 0
    have hxOf_mem : ∀ p ∈ sp.xLags, xOf p.1 = p.2 := by
      have hgen : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Nodup → ∀ p ∈ l,
          (match l.find? (fun q => q.1 == p.1) with | some r => r.2 | none => 0) = p.2 := by
        intro l; induction l with
        | nil => intro _ p hp; exact nomatch hp
        | cons q qs ih =>
          intro hnod p hp
          simp only [List.map_cons, List.nodup_cons] at hnod
          rcases List.mem_cons.mp hp with rfl | hmem
          · simp [List.find?]
          · have hne : q.1 ≠ p.1 := fun heq => hnod.1 (List.mem_map.mpr ⟨p, hmem, heq.symm⟩)
            have hbeq : (q.1 == p.1) = false := beq_eq_false_iff_ne.mpr hne
            simp only [List.find?, hbeq]
            exact ih hnod.2 p hmem
      exact hgen sp.xLags hv4_nodup
    have hxOf_zero : ∀ j, (∀ p ∈ sp.xLags, p.1 ≠ j) → xOf j = 0 := by
      intro j hnone; dsimp [xOf]
      have hf : sp.xLags.find? (fun p => p.1 == j) = none :=
        List.find?_eq_none.mpr fun p hp => by simp [hnone p hp]
      rw [hf]
    let adjCoeff (k : ℕ) : ℝ :=
      if k = n then
        2 * (getMu sp n : ℝ) - (n : ℝ) * (sp.thetaNat : ℝ) + 2 * (sum6jX : ℝ)
      else if k < n then
        2 * ((getMu sp k : ℝ) - (xOf (n - k) : ℝ))
      else
        2 * ((getMu sp k : ℝ) - (xOf (k - n) : ℝ))
    have hrew_adj : 2 * (∑ k ∈ Finset.range (2 * n + 1),
          (getMu sp k : ℝ) * overlapLag N n A B ((n : ℤ) - (k : ℤ))) -
        (n : ℝ) * (sp.thetaNat : ℝ) * overlapLag N n A B 0 =
        (∑ k ∈ Finset.range (2 * n + 1), adjCoeff k * overlapLag N n A B ((n : ℤ) - (k : ℤ))) +
        (sp.xLags.map fun (j, xq) =>
          2 * (xq : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)) -
            6 * (j : ℝ) * overlapLag N n A B 0)).sum := by
      have hsum_x : ∑ j ∈ Finset.Ico 1 n,
          2 * (xOf j : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ))) =
          (sp.xLags.map fun (j, xq) =>
            2 * (xq : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)))).sum := by
        have hsub : ∀ l : List (ℕ × ℕ), (l.map Prod.fst).Nodup →
            (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < n) → (∀ p ∈ l, xOf p.1 = p.2) →
            (∀ j ∈ Finset.Ico 1 n, (∀ p ∈ l, p.1 ≠ j) → xOf j = 0) →
            ∑ j ∈ Finset.Ico 1 n, 2 * (xOf j : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ))) =
            (l.map fun (j, xq) => 2 * (xq : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)))).sum := by
          intro l hnod hbd' hmem hzero
          have hsub_fin : l.toFinset.image Prod.fst ⊆ Finset.Ico 1 n := by
            intro j hj; rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
            have ⟨h1, h2⟩ := hbd' p (List.mem_toFinset.mp hp)
            exact Finset.mem_Ico.mpr ⟨h1, h2⟩
          rw [← Finset.sum_subset hsub_fin]
          · clear hsub_fin hzero
            induction l with
            | nil => simp
            | cons p rest ih =>
              simp only [List.map_cons, List.nodup_cons] at hnod
              simp only [List.toFinset_cons, Finset.image_insert, List.map_cons, List.sum_cons]
              have hnot : p.1 ∉ rest.toFinset.image Prod.fst := by
                intro hm; rcases Finset.mem_image.mp hm with ⟨q, hq, heq⟩
                exact hnod.1 (List.mem_map.mpr ⟨q, List.mem_toFinset.mp hq, heq⟩)
              rw [Finset.sum_insert hnot, hmem p List.mem_cons_self,
                  ih hnod.2 (fun q hq => hbd' q (List.mem_cons_of_mem _ hq))
                    (fun q hq => hmem q (List.mem_cons_of_mem _ hq))]
          · intro j hj hnot
            have hnone : ∀ p ∈ l, p.1 ≠ j := fun p hp heq =>
              hnot (Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, heq⟩)
            rw [hzero j hj hnone]; simp
        exact hsub sp.xLags hv4_nodup (fun p hp => ⟨(hv4_mem p hp).1, (hv4_mem p hp).2.1⟩)
          hxOf_mem (fun j _ => hxOf_zero j)
      have hsum_6j : (sp.xLags.map fun (j, xq) =>
          2 * (xq : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)) -
            6 * (j : ℝ) * overlapLag N n A B 0)).sum =
          (sp.xLags.map fun (j, xq) =>
            2 * (xq : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)))).sum -
          2 * (sum6jX : ℝ) * overlapLag N n A B 0 := by
        have h1 : ∀ l : List (ℕ × ℕ),
            (l.map fun (j, xq) =>
              2 * (xq : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)) -
                6 * (j : ℝ) * overlapLag N n A B 0)).sum =
            (l.map fun (j, xq) =>
              2 * (xq : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ)))).sum -
            2 * (((l.map fun (j, xq) => 6 * j * xq).sum : ℕ) : ℝ) * overlapLag N n A B 0 := by
          intro l; induction l with
          | nil => simp
          | cons p rest ih =>
            rcases p with ⟨j, xq⟩
            simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            linarith
        rw [h1, ← hsum6j_eq]
      have hsp_k : Finset.range (2 * n + 1) = insert 0 (insert (2 * n) (insert n (Finset.Ico 1 n ∪ Finset.Ioo n (2 * n)))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioo]; omega
      have hd_k : Disjoint (Finset.Ico 1 n) (Finset.Ioo n (2 * n)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico, Finset.mem_Ioo] at h1 h2; omega
      have hx0 : xOf n = 0 := hxOf_zero n fun p hp => ne_of_lt (hv4_mem p hp).2.1
      have hni0 : (0 : ℕ) ∉ insert (2 * n) (insert n (Finset.Ico 1 n ∪ Finset.Ioo n (2 * n))) := by simp; omega
      have hni2n : 2 * n ∉ insert n (Finset.Ico 1 n ∪ Finset.Ioo n (2 * n)) := by simp; omega
      have hnin : n ∉ Finset.Ico 1 n ∪ Finset.Ioo n (2 * n) := by simp
      rw [hsum_6j, ← hsum_x, hsp_k]
      simp only [Finset.sum_insert hni0, Finset.sum_insert hni2n, Finset.sum_insert hnin, Finset.sum_union hd_k]
      have hL : ∑ k ∈ Finset.Ico 1 n, adjCoeff k * overlapLag N n A B ((n : ℤ) - (k : ℤ)) =
          2 * (∑ k ∈ Finset.Ico 1 n, (getMu sp k : ℝ) * overlapLag N n A B ((n : ℤ) - (k : ℤ))) -
          ∑ j ∈ Finset.Ico 1 n, 2 * (xOf j : ℝ) * overlapLag N n A B (j : ℤ) := by
        have h1 : ∑ k ∈ Finset.Ico 1 n, adjCoeff k * overlapLag N n A B ((n : ℤ) - (k : ℤ)) =
            ∑ k ∈ Finset.Ico 1 n, (2 * (getMu sp k : ℝ) * overlapLag N n A B ((n : ℤ) - (k : ℤ)) -
              2 * (xOf (n - k) : ℝ) * overlapLag N n A B ((n : ℤ) - (k : ℤ))) :=
          Finset.sum_congr rfl fun k hk => by
            simp only [Finset.mem_Ico] at hk; dsimp [adjCoeff]
            simp [show k ≠ n by omega, hk.2]; ring
        rw [h1, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => by ring
        · refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
          · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Ico] at hk1 hk2; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Ico] at hk
            have heq : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
            rw [heq]
      have hR : ∑ k ∈ Finset.Ioo n (2 * n), adjCoeff k * overlapLag N n A B ((n : ℤ) - (k : ℤ)) =
          2 * (∑ k ∈ Finset.Ioo n (2 * n), (getMu sp k : ℝ) * overlapLag N n A B ((n : ℤ) - (k : ℤ))) -
          ∑ j ∈ Finset.Ico 1 n, 2 * (xOf j : ℝ) * overlapLag N n A B (-(j : ℤ)) := by
        have h1 : ∑ k ∈ Finset.Ioo n (2 * n), adjCoeff k * overlapLag N n A B ((n : ℤ) - (k : ℤ)) =
            ∑ k ∈ Finset.Ioo n (2 * n), (2 * (getMu sp k : ℝ) * overlapLag N n A B ((n : ℤ) - (k : ℤ)) -
              2 * (xOf (k - n) : ℝ) * overlapLag N n A B ((n : ℤ) - (k : ℤ))) :=
          Finset.sum_congr rfl fun k hk => by
            simp only [Finset.mem_Ioo] at hk; dsimp [adjCoeff]
            simp [show k ≠ n by omega, show ¬(k < n) by omega]; ring
        rw [h1, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => by ring
        · refine Finset.sum_bij (fun k _ => k - n) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Ioo, Finset.mem_Ico] at hk ⊢; omega
          · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Ioo] at hk1 hk2; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨n + j, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Ioo] at hk
            have heq : (n : ℤ) - (k : ℤ) = -((k - n : ℕ) : ℤ) := by omega
            rw [heq]
      rw [hL, hR]
      have ha0 : adjCoeff 0 = 2 * (getMu sp 0 : ℝ) := by
        dsimp [adjCoeff]; simp [show ¬(0 = n) by omega, show 0 < n by omega, hx0]
      have ha2n : adjCoeff (2 * n) = 2 * (getMu sp (2 * n) : ℝ) := by
        dsimp [adjCoeff]; simp [show ¬(2 * n = n) by omega, show ¬(2 * n < n) by omega,
          show 2 * n - n = n by omega, hx0]
      have han : adjCoeff n = 2 * (getMu sp n : ℝ) - (n : ℝ) * (sp.thetaNat : ℝ) + 2 * (sum6jX : ℝ) := by
        dsimp [adjCoeff]; simp
      rw [ha0, ha2n, han]
      have hsub_sum : ∑ j ∈ Finset.Ico 1 n, 2 * (xOf j : ℝ) * (overlapLag N n A B (j : ℤ) + overlapLag N n A B (-(j : ℤ))) =
          (∑ j ∈ Finset.Ico 1 n, 2 * (xOf j : ℝ) * overlapLag N n A B (j : ℤ)) +
          (∑ j ∈ Finset.Ico 1 n, 2 * (xOf j : ℝ) * overlapLag N n A B (-(j : ℤ))) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub_sum]; simp only [sub_self]; ring
    rw [hrew_adj]
    have hterm_M : ∀ k ∈ Finset.range (2 * n + 1),
        adjCoeff k * overlapLag N n A B ((n : ℤ) - (k : ℤ)) ≤
          (((if k == 0 || k == 2 * n then 1 else 2 : ℕ) * (if 0 < getMu sp k then (getMu sp k).toNat else 0 : ℕ) : ℕ) : ℝ) * Mval -
          (if k = 0 ∨ k = 2 * n ∨ k = n then (0 : ℝ)
           else if k < n then 2 * (xOf (n - k) : ℝ) * Mval
           else 2 * (xOf (k - n) : ℝ) * Mval) := by
      intro k hk; simp only [Finset.mem_range] at hk
      have hov_nn := overlapLag_nonneg N n A B ((n : ℤ) - (k : ℤ))
      have hM_nn : 0 ≤ Mval := by dsimp [Mval]; positivity
      by_cases hk0 : k = 0
      · subst hk0
        have ha0 : adjCoeff 0 = 2 * (getMu sp 0 : ℝ) := by
          dsimp [adjCoeff]; simp [show ¬(0 = n) by omega, show 0 < n by omega,
            hxOf_zero n fun p hp => ne_of_lt (hv4_mem p hp).2.1]
        rw [ha0]; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, one_mul, true_or, sub_zero, Nat.cast_zero, sub_zero]
        have hbd_M := overlapLag_le_maxOverlap_boundary hN hn2 A B (d := (n : ℤ)) (Or.inl rfl)
        by_cases hm : 0 < getMu sp 0
        · simp only [hm, ↓reduceIte]
          have hto : (((getMu sp 0).toNat : ℕ) : ℝ) = (getMu sp 0 : ℝ) := by
            have : ((getMu sp 0).toNat : ℤ) = getMu sp 0 := Int.toNat_of_nonneg (le_of_lt hm)
            exact_mod_cast this
          rw [hto]; nlinarith [show (0 : ℝ) < (getMu sp 0 : ℝ) by exact_mod_cast hm]
        · simp only [hm, ↓reduceIte, Nat.cast_zero, zero_mul]
          have hle0 : (getMu sp 0 : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hm
          have hov0 := overlapLag_nonneg N n A B (n : ℤ)
          nlinarith
      · by_cases hk2n : k = 2 * n
        · subst hk2n
          have ha2n : adjCoeff (2 * n) = 2 * (getMu sp (2 * n) : ℝ) := by
            dsimp [adjCoeff]; simp [show ¬(2 * n = n) by omega, show ¬(2 * n < n) by omega,
              show 2 * n - n = n by omega, hxOf_zero n fun p hp => ne_of_lt (hv4_mem p hp).2.1]
          rw [ha2n]; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, one_mul, true_or, or_true, sub_zero]
          have hd_eq : (n : ℤ) - ((2 * n : ℕ) : ℤ) = -(n : ℤ) := by push_cast; ring
          rw [hd_eq]
          have hbd_M := overlapLag_le_maxOverlap_boundary hN hn2 A B (d := -(n : ℤ)) (Or.inr rfl)
          by_cases hm : 0 < getMu sp (2 * n)
          · simp only [hm, ↓reduceIte]
            have hto : (((getMu sp (2 * n)).toNat : ℕ) : ℝ) = (getMu sp (2 * n) : ℝ) := by
              have : ((getMu sp (2 * n)).toNat : ℤ) = getMu sp (2 * n) := Int.toNat_of_nonneg (le_of_lt hm)
              exact_mod_cast this
            rw [hto]; nlinarith [show (0 : ℝ) < (getMu sp (2 * n) : ℝ) by exact_mod_cast hm]
          · simp only [hm, ↓reduceIte, Nat.cast_zero, zero_mul]
            have hle0 : (getMu sp (2 * n) : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hm
            have hov2n := overlapLag_nonneg N n A B (-(n : ℤ))
            nlinarith
        · have hbd_M := overlapLag_le_maxOverlap_interior hN hn2 A B (d := (n : ℤ) - (k : ℤ)) (by omega) (by omega)
          have hw2 : (k == 0 || k == 2 * n) = false := by simp [hk0, hk2n]
          simp only [hw2, Bool.false_eq_true, ↓reduceIte]
          by_cases hkn : k = n
          · subst hkn
            have han : adjCoeff n = 2 * (getMu sp n : ℝ) - (n : ℝ) * (sp.thetaNat : ℝ) + 2 * (sum6jX : ℝ) := by
              dsimp [adjCoeff]; simp
            rw [han]; simp only [or_true, ↓reduceIte, sub_zero]
            have hslack_r : 2 * (sum6jX : ℝ) ≤ (n : ℝ) * (sp.thetaNat : ℝ) + 2 * (negMu0 : ℝ) := by
              exact_mod_cast hv4_slack
            have hcoeff_le : 2 * (getMu sp n : ℝ) - (n : ℝ) * (sp.thetaNat : ℝ) + 2 * (sum6jX : ℝ) ≤
                2 * ((if 0 < getMu sp n then (getMu sp n).toNat else 0 : ℕ) : ℝ) := by
              dsimp [negMu0, mu0] at hslack_r
              by_cases hm : 0 < getMu sp n
              · have hnlt : ¬(getMu sp n < 0) := not_lt.mpr (le_of_lt hm)
                simp only [hm, hnlt, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero] at hslack_r ⊢
                have hto : (((getMu sp n).toNat : ℕ) : ℝ) = (getMu sp n : ℝ) := by
                  have : ((getMu sp n).toNat : ℤ) = getMu sp n := Int.toNat_of_nonneg (le_of_lt hm)
                  exact_mod_cast this
                rw [hto]; linarith
              · simp only [hm, ↓reduceIte, Nat.cast_zero, mul_zero]
                by_cases hlt : getMu sp n < 0
                · simp only [hlt, ↓reduceIte] at hslack_r
                  have hto : (((-getMu sp n).toNat : ℕ) : ℝ) = -(getMu sp n : ℝ) := by
                    have : ((-getMu sp n).toNat : ℤ) = -getMu sp n := Int.toNat_of_nonneg (by omega)
                    exact_mod_cast this
                  rw [hto] at hslack_r; linarith
                · have h0 : getMu sp n = 0 := by omega
                  simp [h0] at hslack_r ⊢; linarith
            have hnn_rhs : 0 ≤ 2 * ((if 0 < getMu sp n then (getMu sp n).toNat else 0 : ℕ) : ℝ) := by positivity
            change overlapLag N n A B ((n : ℤ) - (n : ℤ)) ≤ Mval at hbd_M
            push_cast at hcoeff_le hnn_rhs ⊢; nlinarith
          · simp only [hk0, hk2n, hkn, or_self, ↓reduceIte]
            by_cases hlt : k < n
            · have ha : adjCoeff k = 2 * ((getMu sp k : ℝ) - (xOf (n - k) : ℝ)) := by
                dsimp [adjCoeff]; simp [hkn, hlt]
              rw [ha]; simp only [hlt, ↓reduceIte]
              have hx_le : xOf (n - k) = 0 ∨ (0 < xOf (n - k) ∧ (xOf (n - k) : ℤ) ≤ getMu sp k) := by
                by_cases hmem : ∃ p ∈ sp.xLags, p.1 = n - k
                · rcases hmem with ⟨p, hp, hpeq⟩
                  right; rw [← hpeq, hxOf_mem p hp]
                  have hm := hv4_mem p hp
                  have heq : n - p.1 = k := by omega
                  exact ⟨hm.2.2.1, heq ▸ hm.2.2.2.2⟩
                · left; exact hxOf_zero (n - k) fun p hp heq => hmem ⟨p, hp, heq⟩
              rcases hx_le with hx0 | ⟨hxpos, hxle⟩
              · rw [hx0]; simp only [Nat.cast_zero, sub_zero, mul_zero, zero_mul]
                by_cases hm : 0 < getMu sp k
                · simp only [hm, ↓reduceIte]
                  have hto : (((getMu sp k).toNat : ℕ) : ℝ) = (getMu sp k : ℝ) := by
                    have : ((getMu sp k).toNat : ℤ) = getMu sp k := Int.toNat_of_nonneg (le_of_lt hm)
                    exact_mod_cast this
                  push_cast; rw [hto]; nlinarith [show (0 : ℝ) < (getMu sp k : ℝ) by exact_mod_cast hm]
                · simp only [hm, ↓reduceIte, mul_zero, Nat.cast_zero, zero_mul]
                  have hle0 : (getMu sp k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hm
                  nlinarith
              · have hm : 0 < getMu sp k := by omega
                simp only [hm, ↓reduceIte]
                have hto : (((getMu sp k).toNat : ℕ) : ℝ) = (getMu sp k : ℝ) := by
                  have : ((getMu sp k).toNat : ℤ) = getMu sp k := Int.toNat_of_nonneg (le_of_lt hm)
                  exact_mod_cast this
                have hdiff_nn : 0 ≤ (getMu sp k : ℝ) - (xOf (n - k) : ℝ) := by
                  have : (xOf (n - k) : ℝ) ≤ (getMu sp k : ℝ) := by exact_mod_cast hxle
                  linarith
                push_cast; rw [hto]; nlinarith
            · have ha : adjCoeff k = 2 * ((getMu sp k : ℝ) - (xOf (k - n) : ℝ)) := by
                dsimp [adjCoeff]; simp [hkn, hlt]
              rw [ha]; simp only [hlt, ↓reduceIte]
              have hx_le : xOf (k - n) = 0 ∨ (0 < xOf (k - n) ∧ (xOf (k - n) : ℤ) ≤ getMu sp k) := by
                by_cases hmem : ∃ p ∈ sp.xLags, p.1 = k - n
                · rcases hmem with ⟨p, hp, hpeq⟩
                  right; rw [← hpeq, hxOf_mem p hp]
                  have hm := hv4_mem p hp
                  have heq : n + p.1 = k := by omega
                  exact ⟨hm.2.2.1, heq ▸ hm.2.2.2.1⟩
                · left; exact hxOf_zero (k - n) fun p hp heq => hmem ⟨p, hp, heq⟩
              rcases hx_le with hx0 | ⟨hxpos, hxle⟩
              · rw [hx0]; simp only [Nat.cast_zero, sub_zero, mul_zero, zero_mul]
                by_cases hm : 0 < getMu sp k
                · simp only [hm, ↓reduceIte]
                  have hto : (((getMu sp k).toNat : ℕ) : ℝ) = (getMu sp k : ℝ) := by
                    have : ((getMu sp k).toNat : ℤ) = getMu sp k := Int.toNat_of_nonneg (le_of_lt hm)
                    exact_mod_cast this
                  push_cast; rw [hto]; nlinarith [show (0 : ℝ) < (getMu sp k : ℝ) by exact_mod_cast hm]
                · simp only [hm, ↓reduceIte, mul_zero, Nat.cast_zero, zero_mul]
                  have hle0 : (getMu sp k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hm
                  nlinarith
              · have hm : 0 < getMu sp k := by omega
                simp only [hm, ↓reduceIte]
                have hto : (((getMu sp k).toNat : ℕ) : ℝ) = (getMu sp k : ℝ) := by
                  have : ((getMu sp k).toNat : ℤ) = getMu sp k := Int.toNat_of_nonneg (le_of_lt hm)
                  exact_mod_cast this
                have hdiff_nn : 0 ≤ (getMu sp k : ℝ) - (xOf (k - n) : ℝ) := by
                  have : (xOf (k - n) : ℝ) ≤ (getMu sp k : ℝ) := by exact_mod_cast hxle
                  linarith
                push_cast; rw [hto]; nlinarith
    have hsum_M := Finset.sum_le_sum hterm_M
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_M
    have htwoNpos_eq : (twoNpos : ℝ) = ∑ k ∈ Finset.range (2 * n + 1),
        (((if k == 0 || k == 2 * n then 1 else 2 : ℕ) * (if 0 < getMu sp k then (getMu sp k).toNat else 0 : ℕ) : ℕ) : ℝ) := by
      dsimp [twoNpos]; rw [sumNatBounded32_eq_sum (2 * n + 1) _ (by omega)]; push_cast; rfl
    have hsum4X_eq : ∑ k ∈ Finset.range (2 * n + 1),
        (if k = 0 ∨ k = 2 * n ∨ k = n then (0 : ℝ)
         else if k < n then 2 * (xOf (n - k) : ℝ) * Mval
         else 2 * (xOf (k - n) : ℝ) * Mval) = 4 * (sumX : ℝ) * Mval := by
      have hsp_k : Finset.range (2 * n + 1) = insert 0 (insert (2 * n) (insert n (Finset.Ico 1 n ∪ Finset.Ioo n (2 * n)))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioo]; omega
      have hd_k : Disjoint (Finset.Ico 1 n) (Finset.Ioo n (2 * n)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico, Finset.mem_Ioo] at h1 h2; omega
      rw [hsp_k, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_insert (by simp), Finset.sum_union hd_k]
      simp only [true_or, or_true, ↓reduceIte, zero_add]
      have h1 : ∑ k ∈ Finset.Ico 1 n, (if k = 0 ∨ k = 2 * n ∨ k = n then (0 : ℝ)
          else if k < n then 2 * (xOf (n - k) : ℝ) * Mval else 2 * (xOf (k - n) : ℝ) * Mval) =
          2 * (∑ j ∈ Finset.Ico 1 n, (xOf j : ℝ)) * Mval := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Ico] at hk1 hk2; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Ico] at hk
          simp [show k ≠ 0 by omega, show k ≠ 2 * n by omega, show k ≠ n by omega, hk.2]
      have h2 : ∑ k ∈ Finset.Ioo n (2 * n), (if k = 0 ∨ k = 2 * n ∨ k = n then (0 : ℝ)
          else if k < n then 2 * (xOf (n - k) : ℝ) * Mval else 2 * (xOf (k - n) : ℝ) * Mval) =
          2 * (∑ j ∈ Finset.Ico 1 n, (xOf j : ℝ)) * Mval := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_bij (fun k _ => k - n) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ioo, Finset.mem_Ico] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Ioo] at hk1 hk2; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨n + j, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Ioo] at hk
          simp [show k ≠ 0 by omega, show k ≠ 2 * n by omega, show k ≠ n by omega, show ¬(k < n) by omega]
      have hsumX_Ico : ∑ j ∈ Finset.Ico 1 n, (xOf j : ℝ) = (sumX : ℝ) := by
        have hsub : ∀ l : List (ℕ × ℕ), (l.map Prod.fst).Nodup →
            (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 < n) → (∀ p ∈ l, xOf p.1 = p.2) →
            (∀ j ∈ Finset.Ico 1 n, (∀ p ∈ l, p.1 ≠ j) → xOf j = 0) →
            ∑ j ∈ Finset.Ico 1 n, (xOf j : ℝ) = ((l.map Prod.snd).sum : ℝ) := by
          intro l hnod hbd' hmem hzero
          have hsub_fin : l.toFinset.image Prod.fst ⊆ Finset.Ico 1 n := by
            intro j hj; rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
            have ⟨ha, hb⟩ := hbd' p (List.mem_toFinset.mp hp)
            exact Finset.mem_Ico.mpr ⟨ha, hb⟩
          rw [← Finset.sum_subset hsub_fin]
          · clear hsub_fin hzero
            induction l with
            | nil => simp
            | cons p rest ih =>
              simp only [List.map_cons, List.nodup_cons] at hnod
              simp only [List.toFinset_cons, Finset.image_insert, List.map_cons, List.sum_cons, Nat.cast_add]
              have hnot : p.1 ∉ rest.toFinset.image Prod.fst := by
                intro hm; rcases Finset.mem_image.mp hm with ⟨q, hq, heq⟩
                exact hnod.1 (List.mem_map.mpr ⟨q, List.mem_toFinset.mp hq, heq⟩)
              rw [Finset.sum_insert hnot, hmem p List.mem_cons_self,
                  ih hnod.2 (fun q hq => hbd' q (List.mem_cons_of_mem _ hq))
                    (fun q hq => hmem q (List.mem_cons_of_mem _ hq))]
          · intro j hj hnot
            rw [hzero j hj fun p hp heq => hnot (Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, heq⟩)]; simp
        rw [hsumX_eq]
        exact hsub sp.xLags hv4_nodup (fun p hp => ⟨(hv4_mem p hp).1, (hv4_mem p hp).2.1⟩)
          hxOf_mem (fun j _ => hxOf_zero j)
      rw [h1, h2, hsumX_Ico]; ring
    rw [← htwoNpos_eq, hsum4X_eq] at hsum_M
    have htd : (twoDenom : ℝ) = (twoNpos : ℝ) - 4 * (sumX : ℝ) := by
      dsimp [twoDenom]
      have : 4 * sumX ≤ twoNpos := le_of_lt hdenom_pos_nat
      push_cast [Nat.cast_sub this]; ring
    rw [htd]; linarith
  have hnn : 0 ≤ 96 * (n : ℝ) ^ 4 := by positivity
  have hm := mul_le_mul_of_nonneg_left hov_le hnn
  have hrew : 96 * (n : ℝ) ^ 3 *
      ((∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (getMu sp ((n : ℤ) + d).toNat : ℝ) * (2 * (n : ℝ) * overlapLag N n A B (-d))) -
        (trWCNum : ℝ) / 12) -
      96 * (n : ℝ) ^ 5 * (sp.thetaNat : ℝ) * overlapLag N n A B 0 =
      96 * (n : ℝ) ^ 4 * (2 * (∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (getMu sp ((n : ℤ) + d).toNat : ℝ) * overlapLag N n A B (-d)) -
        (n : ℝ) * (sp.thetaNat : ℝ) * overlapLag N n A B 0) -
      8 * (n : ℝ) ^ 3 * (trWCNum : ℝ) := by
    have hpull : ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (getMu sp ((n : ℤ) + d).toNat : ℝ) * (2 * (n : ℝ) * overlapLag N n A B (-d)) =
        2 * (n : ℝ) * ∑ d ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (getMu sp ((n : ℤ) + d).toNat : ℝ) * overlapLag N n A B (-d) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    rw [hpull]; ring
  linarith

/-- Extract all scalar preconditions from `checkTightScalar sp cutCost6 = true`. -/
private lemma checkTightScalar_sound (sp : LeafSpec) (cutCost6 : ℕ)
    (hscalar : checkTightScalar sp cutCost6 = true) :
    let n := sp.n
    let h := n / 2
    let v4 := checkV4Lags sp 0 sp.xLags
    let sumX := v4.2.1
    let sum6jX := v4.2.2
    let mu0 := getMu sp n
    let negMu0 : ℕ := if mu0 < 0 then (-mu0).toNat else 0
    let twoNpos : ℕ := sumNatBounded32 (2 * n + 1) (fun k =>
      let w : ℕ := if k == 0 || k == 2 * n then 1 else 2
      let m := getMu sp k
      let p : ℕ := if 0 < m then m.toNat else 0
      w * p)
    let twoDenom : ℤ := Int.ofNat (twoNpos - 4 * sumX)
    let lam0 := getLam sp 0
    let lamMid := getLam sp h
    let innerLamPairs := sumNatBounded16 (h - 1) (fun k => getLam sp (k + 1))
    let sumLamInner : ℕ := 2 * innerLamPairs + lamMid
    let trWCNum := computeTrWCNum sp
    let nI : ℤ := Int.ofNat n
    let n2 : ℤ := nI * nI
    let baseNum : ℤ :=
      2 * nI * trWCNum
      - 12 * n2 * Int.ofNat sp.g0Nat
      - n2 * Int.ofNat sp.g2Nat
      - 8 * n2 * Int.ofNat lam0
      - 12 * n2 * Int.ofNat sumLamInner
      - Int.ofNat sp.varNum12 * Int.ofNat sp.alpNat
      - 2 * n2 * Int.ofNat cutCost6
    let e0 : ℕ := if lam0 < sp.thetaNat then sp.thetaNat - lam0 else 0
    let eMid : ℕ := if lamMid < sp.thetaNat then sp.thetaNat - lamMid else 0
    let ePairs : ℕ := sumNatBounded16 (h - 1) (fun k =>
      let lv := getLam sp (k + 1)
      if lv < sp.thetaNat then sp.thetaNat - lv else 0)
    let threeEth : ℤ := Int.ofNat (2 * e0 + 6 * ePairs + 3 * eMid)
    (2 ≤ n ∧ n ≤ 500 ∧ n % 2 = 0 ∧ 0 < sp.hLoDen ∧ 0 < sp.hHiDen ∧ (sp.varNum12 = 5 ∨ sp.varNum12 = 8)) ∧
    sp.hLoNum * sp.hHiDen < sp.hHiNum * sp.hLoDen ∧
    checkTChunks sp = true ∧
    v4.1 = true ∧
    2 * sum6jX ≤ n * sp.thetaNat + 2 * negMu0 ∧
    4 * sumX < twoNpos ∧
    tightNum * (24 * n2 * (Int.ofNat sp.hLoDen * Int.ofNat sp.hLoDen) * twoDenom) ≤
      tightDen * ((baseNum * (Int.ofNat sp.hLoDen * Int.ofNat sp.hLoDen)
        - 12 * n2 * Int.ofNat sp.alpNat * (Int.ofNat sp.hLoNum * Int.ofNat sp.hLoNum)
        + 12 * n2 * sp.betInt * Int.ofNat sp.hLoNum * Int.ofNat sp.hLoDen)
        - 4 * n2 * (Int.ofNat sp.hLoDen * Int.ofNat sp.hLoDen) * threeEth) ∧
    tightNum * (24 * n2 * (Int.ofNat sp.hHiDen * Int.ofNat sp.hHiDen) * twoDenom) ≤
      tightDen * ((baseNum * (Int.ofNat sp.hHiDen * Int.ofNat sp.hHiDen)
        - 12 * n2 * Int.ofNat sp.alpNat * (Int.ofNat sp.hHiNum * Int.ofNat sp.hHiNum)
        + 12 * n2 * sp.betInt * Int.ofNat sp.hHiNum * Int.ofNat sp.hHiDen)
        - 4 * n2 * (Int.ofNat sp.hHiDen * Int.ofNat sp.hHiDen) * threeEth) := by
  unfold checkTightScalar at hscalar
  dsimp only [] at hscalar ⊢
  by_cases h1 : (!(decide (2 ≤ sp.n) && decide (sp.n ≤ 500) && (sp.n % 2 == 0) && decide (0 < sp.hLoDen) && decide (0 < sp.hHiDen) && (sp.varNum12 == 5 || sp.varNum12 == 8))) = true
  · simp [h1] at hscalar
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hscalar
  by_cases h2 : (!(checkChunkLengths 32 (2 * sp.n + 1) sp.muChunks &&
      checkChunkLengths 16 (sp.n / 2 + 1) sp.lamChunks &&
      checkChunkLengths 16 (sp.n / 2 + 1) sp.nuChunks &&
      checkChunkLengths 16 (sp.n / 2) sp.tChunks)) = true
  · simp [h2] at hscalar
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hscalar
  by_cases h3 : (!(decide (sp.hLoNum * sp.hHiDen < sp.hHiNum * sp.hLoDen))) = true
  · simp [h3] at hscalar
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hscalar
  by_cases h4 : (!checkTChunks sp) = true
  · simp [h4] at hscalar
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hscalar
  cases hv4 : checkV4Lags sp 0 sp.xLags with
  | mk ok p =>
    rcases p with ⟨sx, s6⟩
    rw [hv4] at hscalar
    dsimp only [] at hscalar ⊢
    by_cases h5 : (!ok) = true
    · simp [h5] at hscalar
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at hscalar
    by_cases h6 : (!(decide (2 * s6 ≤ sp.n * sp.thetaNat + 2 * (if getMu sp sp.n < 0 then (-getMu sp sp.n).toNat else 0)))) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)] at hscalar; simp at hscalar
    rw [ite_eq_right_of_eq_false _ _ (eq_false h6)] at hscalar
    by_cases h7 : (!(decide (4 * sx < sumNatBounded32 (2 * sp.n + 1) (fun k =>
        let w : ℕ := if k == 0 || k == 2 * sp.n then 1 else 2
        let m := getMu sp k
        let p : ℕ := if 0 < m then m.toNat else 0
        w * p)))) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h7)] at hscalar; simp at hscalar
    rw [ite_eq_right_of_eq_false _ _ (eq_false h7)] at hscalar
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, not_or, not_and_or, not_not] at h1 h3 h4 h5 h6 h7
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hscalar
    exact ⟨⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩, h3,
      Bool.eq_true_of_not_eq_false h4, Bool.eq_true_of_not_eq_false h5, h6, h7, hscalar.1, hscalar.2⟩

/-- Interval integral of a finite sum of continuous functions on `[0, 1]`. -/
private lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    (hc : ∀ i ∈ s, Continuous (f i)) :
    ∫ u in (0 : ℝ)..1, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in (0 : ℝ)..1, f i u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hca : Continuous (f a) := hc a (Finset.mem_insert_self a s)
    have hcs : Continuous (fun u => ∑ i ∈ s, f i u) := by
      have hc' : ∀ i ∈ s, Continuous (f i) := fun i hi => hc i (Finset.mem_insert_of_mem hi)
      fun_prop
    rw [intervalIntegral.integral_add (hca.intervalIntegrable _ _) (hcs.intervalIntegrable _ _),
        ih fun i hi => hc i (Finset.mem_insert_of_mem hi)]

/-- Pure real concavity final step extracted from `leaf_lower_bound`. -/
private lemma concavity_final_bound {c0 a b hLo hHi H M D L : ℝ}
    (ha : 0 ≤ a) (hD : 0 < D) (hlt : hLo < hHi)
    (hlo_le : hLo ≤ H) (hhi_le : H ≤ hHi)
    (hdiv : c0 - a * H ^ 2 + b * H ≤ D * M)
    (hend_lo : L * D ≤ c0 - a * hLo ^ 2 + b * hLo)
    (hend_hi : L * D ≤ c0 - a * hHi ^ 2 + b * hHi) :
    L ≤ M := by
  set t : ℝ := (H - hLo) / (hHi - hLo)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hH_comb : H = (1 - t) * hLo + t * hHi := by
    dsimp [t]; have hne : hHi - hLo ≠ 0 := by linarith
    field_simp; ring
  have hsq_conc : H ^ 2 ≤ (1 - t) * hLo ^ 2 + t * hHi ^ 2 := by
    rw [hH_comb]
    have : (1 - t) * hLo ^ 2 + t * hHi ^ 2 - ((1 - t) * hLo + t * hHi) ^ 2 =
        t * (1 - t) * (hHi - hLo) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ht0 (by linarith : 0 ≤ 1 - t)) (sq_nonneg (hHi - hLo))]
  have hb : b * H = (1 - t) * (b * hLo) + t * (b * hHi) := by rw [hH_comb]; ring
  have h1 := mul_le_mul_of_nonneg_left hsq_conc ha
  have h2 := mul_le_mul_of_nonneg_left hend_lo (show 0 ≤ 1 - t by linarith)
  have h3 := mul_le_mul_of_nonneg_left hend_hi ht0
  have hconc : L * D ≤ c0 - a * H ^ 2 + b * H := by
    linarith [show (1 - t) * (L * D) + t * (L * D) = L * D by ring,
      show (1 - t) * (c0 - a * hLo ^ 2 + b * hLo) + t * (c0 - a * hHi ^ 2 + b * hHi) =
        c0 - a * ((1 - t) * hLo ^ 2 + t * hHi ^ 2) + ((1 - t) * (b * hLo) + t * (b * hHi)) by ring]
  exact le_of_mul_le_mul_right (by linarith : L * D ≤ M * D) hD

/-- **Master Pure-H Leaf Soundness Theorem**:
If `checkTightScalar sp cutCost6 = true`, `checkAllOrbits sp.n batches = (true, cutCost6)`,
and both the Odd (`(h + 1) × (h + 1)`) and Even (`(h + 2) × (h + 2)`) blocks of
`base + evalAllOrbitsMat` are PSD (via `blockCert_psd`), then for every $N \ge 1$ and balanced
partition $A \sqcup B = \{1, \dots, 2N\}$ with $-2\mu_f(A) \in [h_{\mathrm{lo}}, h_{\mathrm{hi}}]$,
$$\frac{\mathrm{MaxOverlap}(A, B)}{N} \ge \frac{4017736094050463}{10555311617942400}.$$ -/
theorem leaf_lower_bound {N : ℕ} (hN : 1 ≤ N)
    {A B : Finset ℤ} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N))
    (hcard : A.card = B.card)
    (sp : LeafSpec) (batches : List (List (List CutOrbit))) (cutCost6 : ℕ)
    (hbd : BatchesBounded batches)
    (hscalar : checkTightScalar sp cutCost6 = true)
    (horbits : checkAllOrbits sp.n batches = (true, cutCost6))
    (hodd_psd : ∀ y : Fin (sp.n / 2 + 1) → ℝ,
      0 ≤ ∑ r : Fin (sp.n / 2 + 1), ∑ c : Fin (sp.n / 2 + 1),
        ((baseOddEntry sp r.val c.val + evalAllOrbitsMat false sp.n batches r.val c.val : ℤ) : ℝ) * y r * y c)
    (heven_psd : ∀ y : Fin (sp.n / 2 + 2) → ℝ,
      0 ≤ ∑ r : Fin (sp.n / 2 + 2), ∑ c : Fin (sp.n / 2 + 2),
        ((baseEvenEntry sp r.val c.val + evalAllOrbitsMat true sp.n batches r.val c.val : ℤ) : ℝ) * y r * y c)
    (hH_lo : (sp.hLoNum : ℝ) / (sp.hLoDen : ℝ) ≤ -2 * muF N A)
    (hH_hi : -2 * muF N A ≤ (sp.hHiNum : ℝ) / (sp.hHiDen : ℝ)) :
    (tightNum : ℝ) / (tightDen : ℝ) ≤ (MaxOverlap A B : ℝ) / (N : ℝ) := by
  -- 1. Extract all scalar preconditions from `checkTightScalar sp cutCost6 = true`
  set n := sp.n
  set h := n / 2
  set v4 := checkV4Lags sp 0 sp.xLags
  set sumX := v4.2.1
  set sum6jX := v4.2.2
  set mu0 := getMu sp n
  set negMu0 : ℕ := if mu0 < 0 then (-mu0).toNat else 0
  set twoNpos : ℕ := sumNatBounded32 (2 * n + 1) (fun k =>
    let w : ℕ := if k == 0 || k == 2 * n then 1 else 2
    let m := getMu sp k
    let p : ℕ := if 0 < m then m.toNat else 0
    w * p)
  set twoDenom : ℤ := Int.ofNat (twoNpos - 4 * sumX)
  set lam0 := getLam sp 0
  set lamMid := getLam sp h
  set innerLamPairs := sumNatBounded16 (h - 1) (fun k => getLam sp (k + 1))
  set sumLamInner : ℕ := 2 * innerLamPairs + lamMid
  set trWCNum := computeTrWCNum sp
  set nI : ℤ := Int.ofNat n
  set n2 : ℤ := nI * nI
  set baseNum : ℤ :=
    2 * nI * trWCNum
    - 12 * n2 * Int.ofNat sp.g0Nat
    - n2 * Int.ofNat sp.g2Nat
    - 8 * n2 * Int.ofNat lam0
    - 12 * n2 * Int.ofNat sumLamInner
    - Int.ofNat sp.varNum12 * Int.ofNat sp.alpNat
    - 2 * n2 * Int.ofNat cutCost6
  set e0 : ℕ := if lam0 < sp.thetaNat then sp.thetaNat - lam0 else 0
  set eMid : ℕ := if lamMid < sp.thetaNat then sp.thetaNat - lamMid else 0
  set ePairs : ℕ := sumNatBounded16 (h - 1) (fun k =>
    let lv := getLam sp (k + 1)
    if lv < sp.thetaNat then sp.thetaNat - lv else 0)
  set threeEth : ℤ := Int.ofNat (2 * e0 + 6 * ePairs + 3 * eMid)
  obtain ⟨⟨hn2, hnle, hneven, hlo_pos, hhi_pos, hvar12⟩, hlo_lt_hi, hT_ok, hv4_ok, hv4_slack, hdenom_pos_nat, hend_lo_int, hend_hi_int⟩ :=
    checkTightScalar_sound sp cutCost6 hscalar
  have hn : n = 2 * h := by omega
  have ht_eq : ∀ i < h, getT sp i = tFull sp i := checkTChunks_sound sp hn hn2 hnle hT_ok
  have hv4_eq : checkV4Lags sp 0 sp.xLags = (true, sumX, sum6jX) := by
    dsimp [sumX, sum6jX, v4]; cases hc : checkV4Lags sp 0 sp.xLags with
    | mk ok p => rcases p with ⟨a, b⟩; rw [hc] at hv4_ok; dsimp at hv4_ok; subst hv4_ok; rfl
  obtain ⟨hv4_mem, hv4_nodup, hsumX_eq, hsum6j_eq⟩ := checkV4Lags_sound sp 0 sp.xLags sumX sum6jX hv4_eq
  -- 2. Nonnegativity of `∫_0^1 (v^T baseFullMat v + cutQuad) du` from Odd + Even PSD!
  let v : ℝ → ℕ → ℝ := fun u a => if a = 0 then 1 else if a = 1 then deltaU u else binZ N n A B (a - 2) u
  let yo : ℝ → ℕ → ℝ := fun u r => if r = 0 then 1 else (binZ N n A B (r - 1) u - binZ N n A B (n - (r - 1)) u) / 2
  let ye : ℝ → ℕ → ℝ := fun u r =>
    if r = 0 then deltaU u else if r - 1 = h then binZ N n A B h u
    else (binZ N n A B (r - 1) u + binZ N n A B (n - (r - 1)) u) / 2
  have hpt_nonneg : ∀ u : ℝ,
      0 ≤ quadSum (n + 3) (baseFullMat sp) (v u) +
          (quadSum (h + 1) (evalAllOrbitsMat false n batches) (yo u) +
           quadSum (h + 2) (evalAllOrbitsMat true n batches) (ye u)) := by
    intro u
    have ho_psd : 0 ≤ quadSum (h + 1) (fun r c => baseOddEntry sp r c + evalAllOrbitsMat false n batches r c) (yo u) := by
      have h1 := hodd_psd (fun r => yo u r.val)
      unfold quadSum
      rwa [← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun r _ => (Fin.sum_univ_eq_sum_range _ (h + 1)).symm]
    have he_psd : 0 ≤ quadSum (h + 2) (fun r c => baseEvenEntry sp r c + evalAllOrbitsMat true n batches r c) (ye u) := by
      have h1 := heven_psd (fun r => ye u r.val)
      unfold quadSum
      rwa [← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl fun r _ => (Fin.sum_univ_eq_sum_range _ (h + 2)).symm]
    rw [quadSum_add] at ho_psd he_psd
    -- Apply `eo_quad_decomp` to `baseFullMat sp`
    have ⟨h0z, h1z, hzz⟩ := baseFullMat_refl_sym sp hn
    have hM01 : (baseFullMat sp 0 1 : ℝ) = 0 := by simp [baseFullMat]
    have hM10 : (baseFullMat sp 1 0 : ℝ) = 0 := by simp [baseFullMat]
    have heo := eo_quad_decomp hn (fun r c => (baseFullMat sp r c : ℝ)) hM01 hM10
      (fun a ha => by exact_mod_cast h0z a ha)
      (fun a ha => by rw [baseFullMat_sym sp (2 + (n - a)) 0, baseFullMat_sym sp (2 + a) 0]; exact_mod_cast h0z a ha)
      (fun a ha => by exact_mod_cast h1z a ha)
      (fun a ha => by rw [baseFullMat_sym sp (2 + (n - a)) 1, baseFullMat_sym sp (2 + a) 1]; exact_mod_cast h1z a ha)
      (fun a ha b hb => by exact_mod_cast hzz a ha b hb)
      (v u)
    dsimp only at heo
    have hbase_o : quadSum (h + 1) (baseOddEntry sp) (yo u) =
        ∑ r ∈ Finset.range (h + 1), ∑ c ∈ Finset.range (h + 1),
          (if r = 0 ∧ c = 0 then (baseFullMat sp 0 0 : ℝ)
           else if r = 0 then (baseFullMat sp 0 (2 + (c - 1)) : ℝ) - (baseFullMat sp 0 (2 + (n - (c - 1))) : ℝ)
           else if c = 0 then (baseFullMat sp (2 + (r - 1)) 0 : ℝ) - (baseFullMat sp (2 + (n - (r - 1))) 0 : ℝ)
           else (baseFullMat sp (2 + (r - 1)) (2 + (c - 1)) : ℝ) - (baseFullMat sp (2 + (r - 1)) (2 + (n - (c - 1))) : ℝ)
              - (baseFullMat sp (2 + (n - (r - 1))) (2 + (c - 1)) : ℝ) + (baseFullMat sp (2 + (n - (r - 1))) (2 + (n - (c - 1))) : ℝ)) *
          (if r = 0 then v u 0 else (v u (2 + (r - 1)) - v u (2 + (n - (r - 1)))) / 2) *
          (if c = 0 then v u 0 else (v u (2 + (c - 1)) - v u (2 + (n - (c - 1)))) / 2) := by
      unfold quadSum
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun c hc => ?_
      simp only [Finset.mem_range] at hr hc
      rw [baseFullMat_eo_odd sp hn ht_eq hr hc]
      have hv_eq : ∀ k, (if k = 0 then v u 0 else (v u (2 + (k - 1)) - v u (2 + (n - (k - 1)))) / 2) = yo u k := fun k => by
        dsimp [v, yo]; by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte, show ¬(2 + (k - 1) = 0) by omega, show ¬(2 + (k - 1) = 1) by omega,
            show ¬(2 + (n - (k - 1)) = 0) by omega, show ¬(2 + (n - (k - 1)) = 1) by omega, Nat.add_sub_cancel_left]
      rw [hv_eq r, hv_eq c]
    have hbase_e : quadSum (h + 2) (baseEvenEntry sp) (ye u) =
        ∑ r ∈ Finset.range (h + 2), ∑ c ∈ Finset.range (h + 2),
          (if r = 0 ∧ c = 0 then (baseFullMat sp 1 1 : ℝ)
           else if r = 0 then
             if c - 1 = h then (baseFullMat sp 1 (2 + h) : ℝ)
             else (baseFullMat sp 1 (2 + (c - 1)) : ℝ) + (baseFullMat sp 1 (2 + (n - (c - 1))) : ℝ)
           else if c = 0 then
             if r - 1 = h then (baseFullMat sp (2 + h) 1 : ℝ)
             else (baseFullMat sp (2 + (r - 1)) 1 : ℝ) + (baseFullMat sp (2 + (n - (r - 1))) 1 : ℝ)
           else if r - 1 = h ∧ c - 1 = h then (baseFullMat sp (2 + h) (2 + h) : ℝ)
           else if r - 1 = h then (baseFullMat sp (2 + h) (2 + (c - 1)) : ℝ) + (baseFullMat sp (2 + h) (2 + (n - (c - 1))) : ℝ)
           else if c - 1 = h then (baseFullMat sp (2 + (r - 1)) (2 + h) : ℝ) + (baseFullMat sp (2 + (n - (r - 1))) (2 + h) : ℝ)
           else (baseFullMat sp (2 + (r - 1)) (2 + (c - 1)) : ℝ) + (baseFullMat sp (2 + (r - 1)) (2 + (n - (c - 1))) : ℝ)
              + (baseFullMat sp (2 + (n - (r - 1))) (2 + (c - 1)) : ℝ) + (baseFullMat sp (2 + (n - (r - 1))) (2 + (n - (c - 1))) : ℝ)) *
          (if r = 0 then v u 1 else if r - 1 = h then v u (2 + h) else (v u (2 + (r - 1)) + v u (2 + (n - (r - 1)))) / 2) *
          (if c = 0 then v u 1 else if c - 1 = h then v u (2 + h) else (v u (2 + (c - 1)) + v u (2 + (n - (c - 1)))) / 2) := by
      unfold quadSum
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun c hc => ?_
      simp only [Finset.mem_range] at hr hc
      rw [baseFullMat_eo_even sp hn hr hc]
      have hv_eq : ∀ k, (if k = 0 then v u 1 else if k - 1 = h then v u (2 + h) else (v u (2 + (k - 1)) + v u (2 + (n - (k - 1)))) / 2) = ye u k := fun k => by
        dsimp [v, ye]; by_cases hk : k = 0
        · simp [hk]
        · by_cases hkh : k - 1 = h
          · simp only [hk, hkh, ↓reduceIte, show ¬(2 + h = 0) by omega, show ¬(2 + h = 1) by omega, Nat.add_sub_cancel_left]
          · simp only [hk, hkh, ↓reduceIte, show ¬(2 + (k - 1) = 0) by omega, show ¬(2 + (k - 1) = 1) by omega,
              show ¬(2 + (n - (k - 1)) = 0) by omega, show ¬(2 + (n - (k - 1)) = 1) by omega, Nat.add_sub_cancel_left]
      rw [hv_eq r, hv_eq c]
    have hbase_tot : quadSum (n + 3) (baseFullMat sp) (v u) =
        quadSum (h + 1) (baseOddEntry sp) (yo u) + quadSum (h + 2) (baseEvenEntry sp) (ye u) := by
      rw [hbase_o, hbase_e]; exact heo
    linarith
  have hzc : ∀ i, Continuous (binZ N n A B i) := fun i => continuous_binZ hN (by omega) A B i
  have hvc : ∀ r, Continuous (fun u => v u r) := fun r => by dsimp [v]; unfold deltaU; split_ifs <;> fun_prop
  have hyoc : ∀ r, Continuous (fun u => yo u r) := fun r => by dsimp [yo]; split_ifs <;> fun_prop
  have hyec : ∀ r, Continuous (fun u => ye u r) := fun r => by dsimp [ye]; unfold deltaU; split_ifs <;> fun_prop
  have hc_base : Continuous (fun u => quadSum (n + 3) (baseFullMat sp) (v u)) :=
    continuous_quadSum (n + 3) _ v hvc
  have hc_cut : Continuous (fun u =>
      quadSum (h + 1) (evalAllOrbitsMat false n batches) (yo u) +
      quadSum (h + 2) (evalAllOrbitsMat true n batches) (ye u)) :=
    (continuous_quadSum (h + 1) _ yo hyoc).add (continuous_quadSum (h + 2) _ ye hyec)
  have hint_nonneg : 0 ≤ (∫ u in (0 : ℝ)..1, quadSum (n + 3) (baseFullMat sp) (v u)) +
      ∫ u in (0 : ℝ)..1, (quadSum (h + 1) (evalAllOrbitsMat false n batches) (yo u) +
        quadSum (h + 2) (evalAllOrbitsMat true n batches) (ye u)) := by
    rw [← intervalIntegral.integral_add (hc_base.intervalIntegrable (μ := volume) _ _)
          (hc_cut.intervalIntegrable (μ := volume) _ _)]
    exact intervalIntegral.integral_nonneg (by norm_num) fun u _ => hpt_nonneg u
  have hcut_le := integral_evalAllOrbitsMat_quad_le hN hn hn2 hdisj hunion batches hbd cutCost6 horbits
  -- 3. Upper bound on `∫_0^1 quadSum (n + 3) (baseFullMat sp) (v u) du`!
  set Hval : ℝ := -2 * muF N A
  set Mval : ℝ := (MaxOverlap A B : ℝ) / (N : ℝ)
  have hbase_le : ∫ u in (0 : ℝ)..1, quadSum (n + 3) (baseFullMat sp) (v u) ≤
      96 * (n : ℝ) ^ 4 * (twoDenom : ℝ) * Mval
      - 4 * (n : ℝ) ^ 2 * ((baseNum : ℝ) + 2 * (n : ℝ) ^ 2 * (cutCost6 : ℝ)
          - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * Hval ^ 2
          + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * Hval
          - 4 * (n : ℝ) ^ 2 * (threeEth : ℝ)) := by
    -- Pointwise algebraic expansion of `quadSum (n + 3) (baseFullMat sp) (v u)` for `u ∈ [0, 1]`
    have hpt_base : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        quadSum (n + 3) (baseFullMat sp) (v u) =
          48 * (n : ℝ) ^ 4 * (sp.g0Nat : ℝ)
          + 48 * (n : ℝ) ^ 4 * (sp.g2Nat : ℝ) * (deltaU u) ^ 2
          - 48 * (n : ℝ) ^ 4 * (sp.betInt : ℝ) * binH N n A B u
          + 48 * (n : ℝ) ^ 4 * (sp.alpNat : ℝ) * (binH N n A B u) ^ 2
          + 4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
              ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2)
          + 48 * (n : ℝ) ^ 4 * ∑ i ∈ Finset.range (n + 1),
              ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (binZ N n A B i u) ^ 2
          + 96 * (n : ℝ) ^ 3 * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
              (getMu sp (n + k - i) : ℝ) * (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u) :=
      fun u hu => baseFullMat_pt_decomp hN hdisj hunion hcard sp hn2 hu
    -- Integrate `hpt_base` over `u ∈ [0, 1]`!
    have hcont_fg : ∀ i k, Continuous (fun u => 4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u) := by
      intro i k
      have hfi : Continuous (binF N n A i) := continuous_binF hN (by omega : 1 ≤ n) A i
      have hgk : Continuous (binG N n B k) := by unfold binG; exact continuous_binF hN (by omega : 1 ≤ n) B k
      have hci : Continuous (binC n i) := by unfold binC; split_ifs <;> fun_prop
      have hck : Continuous (binC n k) := by unfold binC; split_ifs <;> fun_prop
      fun_prop
    have hcont_binH : Continuous (binH N n A B) := by
      unfold binH; fun_prop
    have hcont_wrap : Continuous (fun u => (binZ N n A B 0 u + binZ N n A B n u) ^ 2 +
        ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2) := by
      fun_prop
    have hint_eq : ∫ u in (0 : ℝ)..1, quadSum (n + 3) (baseFullMat sp) (v u) =
        48 * (n : ℝ) ^ 4 * (sp.g0Nat : ℝ)
        + 4 * (n : ℝ) ^ 4 * (sp.g2Nat : ℝ)
        - 48 * (n : ℝ) ^ 4 * (sp.betInt : ℝ) * Hval
        + 48 * (n : ℝ) ^ 4 * (sp.alpNat : ℝ) * (∫ u in (0 : ℝ)..1, (binH N n A B u) ^ 2)
        + 4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * (∫ u in (0 : ℝ)..1,
            ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 + ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2))
        + 48 * (n : ℝ) ^ 4 * ∑ i ∈ Finset.range (n + 1),
            ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, (binZ N n A B i u) ^ 2)
        + 96 * (n : ℝ) ^ 3 * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (getMu sp (n + k - i) : ℝ) * (∫ u in (0 : ℝ)..1, (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u)) := by
      rw [intervalIntegral.integral_congr fun u hu => hpt_base u (by rwa [Set.uIcc_of_le (by norm_num)] at hu)]
      have hint1 : IntervalIntegrable (fun u => 48 * (n : ℝ) ^ 4 * (sp.g0Nat : ℝ)) volume 0 1 :=
        continuous_const.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun u => 48 * (n : ℝ) ^ 4 * (sp.g2Nat : ℝ) * (deltaU u) ^ 2) volume 0 1 :=
        (continuous_const.mul ((by unfold deltaU; fun_prop : Continuous deltaU).pow 2)).intervalIntegrable _ _
      have hint3 : IntervalIntegrable (fun u => 48 * (n : ℝ) ^ 4 * (sp.betInt : ℝ) * binH N n A B u) volume 0 1 :=
        (continuous_const.mul hcont_binH).intervalIntegrable _ _
      have hint4 : IntervalIntegrable (fun u => 48 * (n : ℝ) ^ 4 * (sp.alpNat : ℝ) * (binH N n A B u) ^ 2) volume 0 1 :=
        (continuous_const.mul (hcont_binH.pow 2)).intervalIntegrable _ _
      have hint5 : IntervalIntegrable (fun u => 4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) *
          ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 + ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2)) volume 0 1 :=
        (continuous_const.mul hcont_wrap).intervalIntegrable _ _
      have hint6 : IntervalIntegrable (fun u => 48 * (n : ℝ) ^ 4 * ∑ i ∈ Finset.range (n + 1),
          ((getLam sp (if i ≤ n - i then i else n - i) : ℕ) : ℝ) * (binZ N n A B i u) ^ 2) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hint7 : IntervalIntegrable (fun u => 96 * (n : ℝ) ^ 3 * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          (getMu sp (n + k - i) : ℝ) * (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u)) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add ((((hint1.add hint2).sub hint3).add hint4).add hint5 |>.add hint6) hint7,
          intervalIntegral.integral_add ((((hint1.add hint2).sub hint3).add hint4).add hint5) hint6,
          intervalIntegral.integral_add (((hint1.add hint2).sub hint3).add hint4) hint5,
          intervalIntegral.integral_add ((hint1.add hint2).sub hint3) hint4,
          intervalIntegral.integral_sub (hint1.add hint2) hint3,
          intervalIntegral.integral_add hint1 hint2]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, intervalIntegral.integral_const_mul]
      rw [integral_deltaU_sq, integral_binH_eq hN hn2 hdisj hunion hcard]
      rw [intervalIntegral_finset_sum _ _ (fun i _ => by have := hzc i; fun_prop)]
      rw [intervalIntegral_finset_sum _ _ (fun i _ => by
            have := fun k => hcont_fg i k; fun_prop)]
      simp_rw [intervalIntegral.integral_const_mul]
      have hfg_sum : ∀ i ∈ Finset.range (n + 1),
          ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1),
            (getMu sp (n + k - i) : ℝ) * (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u) =
          ∑ k ∈ Finset.range (n + 1), (getMu sp (n + k - i) : ℝ) *
            ∫ u in (0 : ℝ)..1, (4 * binF N n A i u * binG N n B k u - binC n i u * binC n k u) := fun i _ => by
        rw [intervalIntegral_finset_sum _ _ (fun k _ => by have := hcont_fg i k; fun_prop)]
        simp_rw [intervalIntegral.integral_const_mul]
      rw [Finset.sum_congr rfl hfg_sum]; ring
    -- Apply `binH_variance_le_varNum12` to bound the `alpNat` terms!
    have halp_bound :
        48 * (n : ℝ) ^ 4 * (sp.alpNat : ℝ) * (∫ u in (0 : ℝ)..1, (binH N n A B u) ^ 2)
        + 4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * (∫ u in (0 : ℝ)..1,
            ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 + ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2)) ≤
        48 * (n : ℝ) ^ 4 * (sp.alpNat : ℝ) * Hval ^ 2 + 4 * (sp.varNum12 : ℝ) * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) := by
      have hvar := binH_variance_le_varNum12 hN hn2 hvar12 hdisj hunion hcard
      have hexp : ∫ u in (0 : ℝ)..1, (binH N n A B u - Hval) ^ 2 =
          (∫ u in (0 : ℝ)..1, (binH N n A B u) ^ 2) - Hval ^ 2 := by
        have hpt : ∀ u, (binH N n A B u - Hval) ^ 2 = (binH N n A B u) ^ 2 - 2 * Hval * binH N n A B u + Hval ^ 2 :=
          fun u => by ring
        simp_rw [hpt]
        have h1 : IntervalIntegrable (fun u => (binH N n A B u) ^ 2) volume 0 1 :=
          (hcont_binH.pow 2).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun u => 2 * Hval * binH N n A B u) volume 0 1 :=
          (continuous_const.mul hcont_binH).intervalIntegrable _ _
        have h3 : IntervalIntegrable (fun _ : ℝ => Hval ^ 2) volume 0 1 :=
          continuous_const.intervalIntegrable _ _
        rw [intervalIntegral.integral_add (h1.sub h2) h3,
            intervalIntegral.integral_sub h1 h2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
            integral_binH_eq hN hn2 hdisj hunion hcard]
        ring
      rw [hexp] at hvar
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hscale : 0 ≤ 48 * (n : ℝ) ^ 4 * (sp.alpNat : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hvar hscale
      have hrhs : 48 * (n : ℝ) ^ 4 * (sp.alpNat : ℝ) *
          (((sp.varNum12 : ℝ) / (12 * (n : ℝ) ^ 2)) * (1 - (1 / (n : ℝ)) * ∫ u in (0 : ℝ)..1,
            ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 + ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2))) =
          4 * (sp.varNum12 : ℝ) * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) - 4 * (sp.varNum12 : ℝ) * (n : ℝ) * (sp.alpNat : ℝ) * ∫ u in (0 : ℝ)..1,
            ((binZ N n A B 0 u + binZ N n A B n u) ^ 2 + ∑ i ∈ Finset.Ico 1 n, (binZ N n A B i u) ^ 2) := by
        field_simp; ring
      linarith
    have hlam_bound := lam_integral_bound hN hdisj hunion sp hn hn2 hnle
    have hmu_bound := mu_overlap_bound hN hdisj hunion sp hn hn2 hnle sumX sum6jX
      hv4_mem hv4_nodup hsumX_eq hsum6j_eq hv4_slack hdenom_pos_nat
    rw [hint_eq]
    have hbaseNum_cast : (baseNum : ℝ) =
        2 * (n : ℝ) * (trWCNum : ℝ)
        - 12 * (n : ℝ) ^ 2 * (sp.g0Nat : ℝ)
        - (n : ℝ) ^ 2 * (sp.g2Nat : ℝ)
        - 8 * (n : ℝ) ^ 2 * (lam0 : ℝ)
        - 12 * (n : ℝ) ^ 2 * (sumLamInner : ℝ)
        - (sp.varNum12 : ℝ) * (sp.alpNat : ℝ)
        - 2 * (n : ℝ) ^ 2 * (cutCost6 : ℝ) := by
      dsimp [baseNum, n2, nI]; push_cast; ring
    rw [hbaseNum_cast]; linarith
  -- 4. Combine `hint_nonneg`, `hcut_le`, `hbase_le`, and concavity of `Q(H)` on `[hLo, hHi]`!
  have hmain : 4 * (n : ℝ) ^ 2 * ((baseNum : ℝ) - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * Hval ^ 2
      + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * Hval - 4 * (n : ℝ) ^ 2 * (threeEth : ℝ)) ≤
      96 * (n : ℝ) ^ 4 * (twoDenom : ℝ) * Mval := by
    linarith
  have hn2_pos : (0 : ℝ) < 4 * (n : ℝ) ^ 2 := by positivity
  have hdiv : (baseNum : ℝ) - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * Hval ^ 2
      + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * Hval - 4 * (n : ℝ) ^ 2 * (threeEth : ℝ) ≤
      24 * (n : ℝ) ^ 2 * (twoDenom : ℝ) * Mval := by
    nlinarith
  -- Concavity of `f(H) = baseNum - 12 n^2 alp H^2 + 12 n^2 bet H - 4 n^2 threeEth` on `[hLo, hHi]`:
  set hLo : ℝ := (sp.hLoNum : ℝ) / (sp.hLoDen : ℝ)
  set hHi : ℝ := (sp.hHiNum : ℝ) / (sp.hHiDen : ℝ)
  have hqLo_pos : (0 : ℝ) < sp.hLoDen := by exact_mod_cast hlo_pos
  have hqHi_pos : (0 : ℝ) < sp.hHiDen := by exact_mod_cast hhi_pos
  have hend_lo : (tightNum : ℝ) / (tightDen : ℝ) * (24 * (n : ℝ) ^ 2 * (twoDenom : ℝ)) ≤
      (baseNum : ℝ) - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * hLo ^ 2
        + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * hLo - 4 * (n : ℝ) ^ 2 * (threeEth : ℝ) := by
    have h1 : (tightNum : ℝ) * (24 * (n : ℝ) ^ 2 * ((sp.hLoDen : ℝ) * (sp.hLoDen : ℝ)) * (twoDenom : ℝ)) ≤
        (tightDen : ℝ) * (((baseNum : ℝ) * ((sp.hLoDen : ℝ) * (sp.hLoDen : ℝ))
          - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * ((sp.hLoNum : ℝ) * (sp.hLoNum : ℝ))
          + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * (sp.hLoNum : ℝ) * (sp.hLoDen : ℝ))
          - 4 * (n : ℝ) ^ 2 * ((sp.hLoDen : ℝ) * (sp.hLoDen : ℝ)) * (threeEth : ℝ)) := by
      have := hend_lo_int; dsimp [n2, nI] at this
      have hc : (((tightNum * (24 * ((n : ℤ) * (n : ℤ)) * ((sp.hLoDen : ℤ) * (sp.hLoDen : ℤ)) * twoDenom) : ℤ) : ℝ) ≤
          ((tightDen * ((baseNum * ((sp.hLoDen : ℤ) * (sp.hLoDen : ℤ))
            - 12 * ((n : ℤ) * (n : ℤ)) * (sp.alpNat : ℤ) * ((sp.hLoNum : ℤ) * (sp.hLoNum : ℤ))
            + 12 * ((n : ℤ) * (n : ℤ)) * sp.betInt * (sp.hLoNum : ℤ) * (sp.hLoDen : ℤ))
            - 4 * ((n : ℤ) * (n : ℤ)) * ((sp.hLoDen : ℤ) * (sp.hLoDen : ℤ)) * threeEth) : ℤ) : ℝ)) := by
        exact_mod_cast this
      push_cast at hc; linarith
    have htden_pos : (0 : ℝ) < (tightDen : ℝ) := by norm_num [tightDen]
    have hq2_pos : (0 : ℝ) < (sp.hLoDen : ℝ) * (sp.hLoDen : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ htden_pos]
    dsimp [hLo]
    have hfield : ((tightDen : ℝ) * ((baseNum : ℝ) - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * ((sp.hLoNum : ℝ) / (sp.hLoDen : ℝ)) ^ 2
          + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * ((sp.hLoNum : ℝ) / (sp.hLoDen : ℝ))
          - 4 * (n : ℝ) ^ 2 * (threeEth : ℝ))) * ((sp.hLoDen : ℝ) * (sp.hLoDen : ℝ)) =
        (tightDen : ℝ) * (((baseNum : ℝ) * ((sp.hLoDen : ℝ) * (sp.hLoDen : ℝ))
          - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * ((sp.hLoNum : ℝ) * (sp.hLoNum : ℝ))
          + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * (sp.hLoNum : ℝ) * (sp.hLoDen : ℝ))
          - 4 * (n : ℝ) ^ 2 * ((sp.hLoDen : ℝ) * (sp.hLoDen : ℝ)) * (threeEth : ℝ)) := by
      field_simp
    exact le_of_mul_le_mul_right (by linarith) hq2_pos
  have hend_hi : (tightNum : ℝ) / (tightDen : ℝ) * (24 * (n : ℝ) ^ 2 * (twoDenom : ℝ)) ≤
      (baseNum : ℝ) - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * hHi ^ 2
        + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * hHi - 4 * (n : ℝ) ^ 2 * (threeEth : ℝ) := by
    have h1 : (tightNum : ℝ) * (24 * (n : ℝ) ^ 2 * ((sp.hHiDen : ℝ) * (sp.hHiDen : ℝ)) * (twoDenom : ℝ)) ≤
        (tightDen : ℝ) * (((baseNum : ℝ) * ((sp.hHiDen : ℝ) * (sp.hHiDen : ℝ))
          - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * ((sp.hHiNum : ℝ) * (sp.hHiNum : ℝ))
          + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * (sp.hHiNum : ℝ) * (sp.hHiDen : ℝ))
          - 4 * (n : ℝ) ^ 2 * ((sp.hHiDen : ℝ) * (sp.hHiDen : ℝ)) * (threeEth : ℝ)) := by
      have := hend_hi_int; dsimp [n2, nI] at this
      have hc : (((tightNum * (24 * ((n : ℤ) * (n : ℤ)) * ((sp.hHiDen : ℤ) * (sp.hHiDen : ℤ)) * twoDenom) : ℤ) : ℝ) ≤
          ((tightDen * ((baseNum * ((sp.hHiDen : ℤ) * (sp.hHiDen : ℤ))
            - 12 * ((n : ℤ) * (n : ℤ)) * (sp.alpNat : ℤ) * ((sp.hHiNum : ℤ) * (sp.hHiNum : ℤ))
            + 12 * ((n : ℤ) * (n : ℤ)) * sp.betInt * (sp.hHiNum : ℤ) * (sp.hHiDen : ℤ))
            - 4 * ((n : ℤ) * (n : ℤ)) * ((sp.hHiDen : ℤ) * (sp.hHiDen : ℤ)) * threeEth) : ℤ) : ℝ)) := by
        exact_mod_cast this
      push_cast at hc; linarith
    have htden_pos : (0 : ℝ) < (tightDen : ℝ) := by norm_num [tightDen]
    have hq2_pos : (0 : ℝ) < (sp.hHiDen : ℝ) * (sp.hHiDen : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ htden_pos]
    dsimp [hHi]
    have hfield : ((tightDen : ℝ) * ((baseNum : ℝ) - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * ((sp.hHiNum : ℝ) / (sp.hHiDen : ℝ)) ^ 2
          + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * ((sp.hHiNum : ℝ) / (sp.hHiDen : ℝ))
          - 4 * (n : ℝ) ^ 2 * (threeEth : ℝ))) * ((sp.hHiDen : ℝ) * (sp.hHiDen : ℝ)) =
        (tightDen : ℝ) * (((baseNum : ℝ) * ((sp.hHiDen : ℝ) * (sp.hHiDen : ℝ))
          - 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ) * ((sp.hHiNum : ℝ) * (sp.hHiNum : ℝ))
          + 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ) * (sp.hHiNum : ℝ) * (sp.hHiDen : ℝ))
          - 4 * (n : ℝ) ^ 2 * ((sp.hHiDen : ℝ) * (sp.hHiDen : ℝ)) * (threeEth : ℝ)) := by
      field_simp
    exact le_of_mul_le_mul_right (by linarith) hq2_pos
  have hlt_h : hLo < hHi := by
    have hnum_r : (sp.hLoNum : ℝ) * (sp.hHiDen : ℝ) < (sp.hHiNum : ℝ) * (sp.hLoDen : ℝ) := by exact_mod_cast hlo_lt_hi
    dsimp [hLo, hHi]; rwa [div_lt_div_iff₀ hqLo_pos hqHi_pos]
  have hdenom_pos : (0 : ℝ) < 24 * (n : ℝ) ^ 2 * (twoDenom : ℝ) := by
    have htd_pos : (0 : ℝ) < (twoDenom : ℝ) := by
      dsimp [twoDenom]; exact_mod_cast Nat.sub_pos_of_lt hdenom_pos_nat
    positivity
  exact concavity_final_bound
    (c0 := (baseNum : ℝ) - 4 * (n : ℝ) ^ 2 * (threeEth : ℝ))
    (a := 12 * (n : ℝ) ^ 2 * (sp.alpNat : ℝ))
    (b := 12 * (n : ℝ) ^ 2 * (sp.betInt : ℝ))
    (by positivity) hdenom_pos hlt_h hH_lo hH_hi
    (by linarith) (by linarith) (by linarith)

end Erdos36
