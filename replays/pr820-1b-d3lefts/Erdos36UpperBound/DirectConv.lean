/-
Copyright 2026 J. P. Samar. Apache-2.0.
Zero-sorry, zero-native_decide Sharded Direct Block-Convolution Engine for Erdos #36 (C_{1b}).
Each output block `S_t = C_{t-1} / X + C_t % X` is verified independently in `< 2.5 GB` RAM
and parallelizes across 21–42 cores (zero NTT memory blowup, zero carry storage).
-/
module

public import Erdos36UpperBound.DiscreteBridge

@[expose] public section

namespace Erdos36UpperBound

open Erdos36UB

/-- Direct `t`-th convolution coefficient `∑_{r=0}^{t} As[r] * Bs[t - r]`. -/
def convCoeff (As Bs : List Nat) (t : Nat) : Nat :=
  ∑ r ∈ Finset.range (t + 1), As.getD r 0 * Bs.getD (t - r) 0

/-- Local carry-free output block `S_t = C_{t-1} / X + C_t % X`. -/
def sliceBlock (X : Nat) (As Bs : List Nat) (t : Nat) : Nat :=
  (if t == 0 then 0 else convCoeff As Bs (t - 1) / X) + convCoeff As Bs t % X

/-- Pure Nat-recursive fast convolution coefficient (skips zero blocks, zero Finset overhead!). -/
def convCoeffFastAux (As Bs : List Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let a := As.getD n 0
    let b := Bs.getD (t - n) 0
    let term := if a == 0 || b == 0 then 0 else a * b
    convCoeffFastAux As Bs t n + term

def convCoeffFast (As Bs : List Nat) (t : Nat) : Nat :=
  convCoeffFastAux As Bs t (t + 1)

theorem convCoeffFastAux_eq (As Bs : List Nat) (t : Nat) :
    ∀ n, convCoeffFastAux As Bs t n = ∑ r ∈ Finset.range n, As.getD r 0 * Bs.getD (t - r) 0 := by
  intro n
  induction n with
  | zero => simp [convCoeffFastAux]
  | succ n ih =>
    rw [convCoeffFastAux, ih, Finset.sum_range_succ]
    congr 1
    by_cases ha : As.getD n 0 = 0
    · simp [ha]
    · by_cases hb : Bs.getD (t - n) 0 = 0
      · simp [hb]
      · have h1 : (As.getD n 0 == 0) = false := beq_false_of_ne ha
        have h2 : (Bs.getD (t - n) 0 == 0) = false := beq_false_of_ne hb
        simp [h1, h2]

theorem convCoeffFast_eq (As Bs : List Nat) (t : Nat) :
    convCoeffFast As Bs t = convCoeff As Bs t :=
  convCoeffFastAux_eq As Bs t (t + 1)

/-- Check a contiguous shard `[t0, t0 + len)` of output blocks using pure Nat `convCoeffFast`,
    computing each `C_t` ONCE! -/
def checkConvRangeFast (X b T_max d : Nat) (As Bs : List Nat) (t0 : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | len + 1, prevHi =>
    let ct := convCoeffFast As Bs t0
    checkTree (prevHi + ct % X) b T_max d &&
      checkConvRangeFast X b T_max d As Bs (t0 + 1) len (ct / X)

theorem checkConvRangeFast_sound (X b T_max d : Nat) (As Bs : List Nat) :
    ∀ len t0 prevHi,
      (t0 = 0 → prevHi = 0) →
      (t0 > 0 → prevHi = convCoeffFast As Bs (t0 - 1) / X) →
      checkConvRangeFast X b T_max d As Bs t0 len prevHi = true →
      ∀ t, t0 ≤ t → t < t0 + len → checkTree (sliceBlock X As Bs t) b T_max d = true := by
  intro len
  induction len with
  | zero => intro _ _ _ _ _ t h1 h2; omega
  | succ len ih =>
    intro t0 prevHi h0 hpos hchk t h1 h2
    simp only [checkConvRangeFast, Bool.and_eq_true] at hchk
    by_cases ht : t = t0
    · subst ht
      unfold sliceBlock
      by_cases hz : t = 0
      · subst hz
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [h0 rfl, convCoeffFast_eq] at hchk
        exact hchk.1
      · have hne : (t == 0) = false := beq_false_of_ne hz
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [hpos (by omega), convCoeffFast_eq, convCoeffFast_eq] at hchk
        exact hchk.1
    · exact ih (t0 + 1) (convCoeffFast As Bs t0 / X) (by omega)
        (fun _ => by simp) hchk.2 t (by omega) (by omega)

/-- Helper: `polyEval X cs = ∑ r ∈ range cs.length, cs.getD r 0 * X^r`. -/
theorem polyEval_eq_sum_getD (X : Nat) :
    ∀ cs : List Nat, polyEval X cs = ∑ r ∈ Finset.range cs.length, cs.getD r 0 * X ^ r := by
  intro cs
  induction cs with
  | nil => simp [polyEval]
  | cons c cs ih =>
    simp only [polyEval, List.length_cons, Finset.sum_range_succ', Nat.pow_zero, Nat.mul_one,
               List.getD_cons_zero, List.getD_cons_succ, ih]
    rw [Finset.mul_sum]
    have : (∑ k ∈ Finset.range cs.length, cs.getD k 0 * X ^ (k + 1)) =
           ∑ k ∈ Finset.range cs.length, X * (cs.getD k 0 * X ^ k) := by
      apply Finset.sum_congr rfl; intro k _; rw [Nat.pow_succ]; ring
    rw [this]; omega

/-- Product of two `R`-block polynomials equals `∑_{t=0}^{2R-1} convCoeff As Bs t * X^t`. -/
theorem polyEval_mul_eq_convCoeff (X R : Nat) (As Bs : List Nat)
    (hAs : As.length = R) (hBs : Bs.length = R) :
    polyEval X As * polyEval X Bs =
      ∑ t ∈ Finset.range (2 * R), convCoeff As Bs t * X ^ t := by
  rw [polyEval_eq_sum_getD, polyEval_eq_sum_getD, hAs, hBs]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hinner : ∀ r ∈ Finset.range R, ∀ s ∈ Finset.range R,
      As.getD r 0 * X ^ r * (Bs.getD s 0 * X ^ s) =
      ∑ t ∈ Finset.range (2 * R), (if r + s = t then As.getD r 0 * Bs.getD s 0 else 0) * X ^ t := by
    intro r hr s hs
    have hr' : r < R := Finset.mem_range.mp hr
    have hs' : s < R := Finset.mem_range.mp hs
    rw [Finset.sum_eq_single (r + s)]
    · simp only [↓reduceIte, Nat.pow_add]; ring
    · intro t _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have h1 : (∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R, As.getD r 0 * X ^ r * (Bs.getD s 0 * X ^ s)) =
      ∑ r ∈ Finset.range R, ∑ s ∈ Finset.range R,
        ∑ t ∈ Finset.range (2 * R), (if r + s = t then As.getD r 0 * Bs.getD s 0 else 0) * X ^ t := by
    apply Finset.sum_congr rfl; intro r hr
    apply Finset.sum_congr rfl; intro s hs
    exact hinner r hr s hs
  rw [h1]
  have hswap : ∀ r ∈ Finset.range R,
      (∑ s ∈ Finset.range R, ∑ t ∈ Finset.range (2 * R),
        (if r + s = t then As.getD r 0 * Bs.getD s 0 else 0) * X ^ t) =
      ∑ t ∈ Finset.range (2 * R), ∑ s ∈ Finset.range R,
        (if r + s = t then As.getD r 0 * Bs.getD s 0 else 0) * X ^ t :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t ht
  have hterm : ∀ r ∈ Finset.range R,
      (∑ s ∈ Finset.range R, (if r + s = t then As.getD r 0 * Bs.getD s 0 else 0) * X ^ t) =
      (if r ≤ t ∧ t - r < R then As.getD r 0 * Bs.getD (t - r) 0 else 0) * X ^ t := by
    intro r _
    by_cases hrt : r ≤ t ∧ t - r < R
    · rw [Finset.sum_eq_single (t - r)]
      · simp [hrt, Nat.add_sub_of_le hrt.1]
      · intro s _ hne
        have : r + s ≠ t := by omega
        simp [this]
      · intro h; exact absurd (Finset.mem_range.mpr hrt.2) h
    · simp only [if_neg hrt, Nat.zero_mul]
      apply Finset.sum_eq_zero; intro s hs
      have hs' : s < R := Finset.mem_range.mp hs
      have : r + s ≠ t := by intro heq; exact hrt ⟨by omega, by omega⟩
      simp [this]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  unfold convCoeff
  have hgetA : ∀ r, R ≤ r → As.getD r 0 = 0 := by
    intro r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hAs]; exact hr)]; rfl
  have hgetB : ∀ s, R ≤ s → Bs.getD s 0 = 0 := by
    intro s hs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hBs]; exact hs)]; rfl
  -- Both sums agree term-by-term over Finset.range (max R (t + 1))
  let M := max R (t + 1)
  have hL : (∑ r ∈ Finset.range R, if r ≤ t ∧ t - r < R then As.getD r 0 * Bs.getD (t - r) 0 else 0) =
      ∑ r ∈ Finset.range M, As.getD r 0 * Bs.getD (t - r) 0 * (if r ≤ t then 1 else 0) := by
    trans (∑ r ∈ Finset.range R, As.getD r 0 * Bs.getD (t - r) 0 * (if r ≤ t then 1 else 0))
    · apply Finset.sum_congr rfl; intro r _
      by_cases h1 : r ≤ t
      · by_cases h2 : t - r < R
        · simp [h1, h2]
        · rw [hgetB (t - r) (by omega)]; simp [h1, h2]
      · simp [h1]
    · apply Finset.sum_subset (Finset.range_mono (Nat.le_max_left R (t + 1)))
      intro r _ hnr
      have hrge : R ≤ r := by simp only [Finset.mem_range] at hnr; omega
      rw [hgetA r hrge]; simp
  have hR' : (∑ r ∈ Finset.range (t + 1), As.getD r 0 * Bs.getD (t - r) 0) =
      ∑ r ∈ Finset.range M, As.getD r 0 * Bs.getD (t - r) 0 * (if r ≤ t then 1 else 0) := by
    trans (∑ r ∈ Finset.range (t + 1), As.getD r 0 * Bs.getD (t - r) 0 * (if r ≤ t then 1 else 0))
    · apply Finset.sum_congr rfl; intro r hr
      have : r ≤ t := by have := Finset.mem_range.mp hr; omega
      simp [this]
    · apply Finset.sum_subset (Finset.range_mono (Nat.le_max_right R (t + 1)))
      intro r _ hnr
      have : ¬ (r ≤ t) := by simp only [Finset.mem_range] at hnr; omega
      simp [this]
  rw [hL, hR']

/-- Telescoping identity: `polyEval X (ofFn (sliceBlock X As Bs)) = polyEval X As * polyEval X Bs`! -/
theorem polyEval_sliceBlocks (X R : Nat) (hR : 0 < R) (As Bs : List Nat)
    (hAs : As.length = R) (hBs : Bs.length = R) :
    polyEval X (List.ofFn (fun t : Fin (2 * R) => sliceBlock X As Bs t.val)) =
      polyEval X As * polyEval X Bs := by
  rw [polyEval_mul_eq_convCoeff X R As Bs hAs hBs, polyEval_eq_sum_getD]
  have hlen : (List.ofFn (fun t : Fin (2 * R) => sliceBlock X As Bs t.val)).length = 2 * R := by simp
  rw [hlen]
  have hget : ∀ t ∈ Finset.range (2 * R),
      (List.ofFn (fun t : Fin (2 * R) => sliceBlock X As Bs t.val)).getD t 0 * X ^ t =
      sliceBlock X As Bs t * X ^ t := by
    intro t ht
    have ht' : t < 2 * R := Finset.mem_range.mp ht
    have hlt : t < (List.ofFn (fun t : Fin (2 * R) => sliceBlock X As Bs t.val)).length := by simp [ht']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
               List.getElem_ofFn]
  rw [Finset.sum_congr rfl hget]
  -- Expand sliceBlock and telescope!
  have hlast0 : convCoeff As Bs (2 * R - 1) = 0 := by
    unfold convCoeff
    apply Finset.sum_eq_zero; intro r hr
    by_cases h1 : R ≤ r
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show As.length ≤ r by omega)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show Bs.length ≤ 2 * R - 1 - r by omega)]
  have htele : ∀ n,
      (∑ t ∈ Finset.range (n + 1), sliceBlock X As Bs t * X ^ t) +
        (convCoeff As Bs n / X) * X ^ (n + 1) =
      ∑ t ∈ Finset.range (n + 1), convCoeff As Bs t * X ^ t := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.sum_range_one, sliceBlock, beq_self_eq_true, ↓reduceIte,
                 Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.pow_one]
      have hdm := Nat.div_add_mod (convCoeff As Bs 0) X
      rw [Nat.mul_comm] at hdm; omega
    | succ m ih =>
      rw [Finset.sum_range_succ (fun t => sliceBlock X As Bs t * X ^ t),
          Finset.sum_range_succ (fun t => convCoeff As Bs t * X ^ t)]
      have hsb : sliceBlock X As Bs (m + 1) = convCoeff As Bs m / X + convCoeff As Bs (m + 1) % X := by
        unfold sliceBlock
        have hne : (m + 1 == 0) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      rw [hsb, Nat.add_mul]
      have hdm : X * (convCoeff As Bs (m + 1) / X) + convCoeff As Bs (m + 1) % X =
          convCoeff As Bs (m + 1) := Nat.div_add_mod (convCoeff As Bs (m + 1)) X
      have hmul : (convCoeff As Bs (m + 1) / X) * X ^ (m + 1 + 1) +
          (convCoeff As Bs (m + 1) % X) * X ^ (m + 1) =
          convCoeff As Bs (m + 1) * X ^ (m + 1) := by
        have hpow : X ^ (m + 1 + 1) = X * X ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm _ X, ← Nat.add_mul, hdm]
      omega
  have hfin := htele (2 * R - 1)
  have h2R : 2 * R - 1 + 1 = 2 * R := by omega
  rw [h2R, hlast0, Nat.zero_div, Nat.zero_mul, Nat.add_zero] at hfin
  exact hfin

/-- Master Sharded Direct Block-Convolution Certificate Theorem (ZERO NTT, < 2.5 GB RAM/shard!):
    Given `R` blocks `As` and `R` blocks `Bs` (each `M = 2^d` slots of `b` bits, `N = R * M`),
    if:
    1. Every paired block `(As[r], Bs[R - 1 - r])` passes `verifyBlockPair` with sum `S_r`,
    2. `2 * ∑ S_r = N * D`,
    3. Every output block `t < 2 * R` passes `checkTree (sliceBlock X As Bs t) b T_max d = true`,
    then `stepFun N D q` is a valid Erdős #36 witness with `OverlapInt ≤ 2 * T_max / (N * D^2)`! -/
theorem master_direct_certificate
    (b d R D T_max : Nat)
    (hR : 0 < R) (hD : 0 < D) (hDb : D < 2 ^ b)
    (hno_carry : R * 2 ^ d * (D * D) < 2 ^ b)
    (As Bs Ss : List Nat)
    (hAs_len : As.length = R) (hBs_len : Bs.length = R) (hSs_len : Ss.length = R)
    (hpairs : ∀ (r : Nat) (hr : r < R),
      verifyBlockPair (As[r]'(by omega)) (Bs[R - 1 - r]'(by omega)) b D d =
        some (Ss[r]'(by omega)))
    (hsum_eq : 2 * Ss.sum = R * 2 ^ d * D)
    (hslices : ∀ t < 2 * R, checkTree (sliceBlock (2 ^ (b * 2 ^ d)) As Bs t) b T_max d = true) :
    let N := R * 2 ^ d
    let P := polyEval (2 ^ (b * 2 ^ d)) As
    let q : Fin N → Nat := fun i => limb (2 ^ b) P i.val
    IsValidWitness (stepFun N D q) ∧
    ∀ x : ℝ, OverlapInt (stepFun N D q) x ≤ (2 * (T_max : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) := by
  -- Reuse master_fermat_certificate? Even cleaner: plug polyEval_sliceBlocks directly into checkAllBlocks_sound!
  intro N P q
  let M := 2 ^ d
  let B := 2 ^ b
  let X := 2 ^ (b * M)
  have hB_pos : 0 < B := Nat.pow_pos (by omega)
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  have hN_pos : 0 < N := Nat.mul_pos hR hM_pos
  have hX_eq : B ^ M = X := by
    show (2 ^ b) ^ (2 ^ d) = 2 ^ (b * 2 ^ d); rw [← Nat.pow_mul]
  have hPQ_bound : ∀ t, limb B (P * polyEval X Bs) t ≤ T_max := by
    have hss : ∀ s ∈ List.ofFn (fun t : Fin (2 * R) => sliceBlock X As Bs t.val),
        checkTree s b T_max d = true := by
      intro s hs
      rw [List.mem_ofFn] at hs
      rcases hs with ⟨t, rfl⟩
      exact hslices t.val t.isLt
    intro t
    rw [← polyEval_sliceBlocks X R hR As Bs hAs_len hBs_len]
    exact checkAllBlocks_sound b T_max d _ hss t
  -- 1. Extract per-block properties from verifyBlockPair_sound
  have hpair_props : ∀ (r : Nat) (hr : r < R),
      As[r]'(by omega) < X ∧
      Bs[R - 1 - r]'(by omega) < X ∧
      (∀ k < M, limb B (As[r]'(by omega)) k ≤ D) ∧
      (∀ k < M, limb B (Bs[R - 1 - r]'(by omega)) (M - 1 - k) = D - limb B (As[r]'(by omega)) k) ∧
      (∑ k ∈ Finset.range M, limb B (As[r]'(by omega)) k) = Ss[r]'(by omega) :=
    fun r hr => verifyBlockPair_sound b D hDb d _ _ _ (hpairs r hr)
  have hAs_lt : ∀ a ∈ As, a < X := by
    intro a ha; rw [List.mem_iff_getElem] at ha; rcases ha with ⟨r, hr, rfl⟩
    exact (hpair_props r (by omega)).1
  have hBs_lt : ∀ b' ∈ Bs, b' < X := by
    intro b' hb'; rw [List.mem_iff_getElem] at hb'; rcases hb' with ⟨r, hr, rfl⟩
    have hr' : R - 1 - r < R := by omega
    have hidx : R - 1 - (R - 1 - r) = r := by omega
    have hp := (hpair_props (R - 1 - r) hr').2.1
    simpa [hidx] using hp
  have hlimb_poly : ∀ (cs : List Nat), (∀ c ∈ cs, c < X) →
      ∀ (r k : Nat) (hr : r < cs.length) (hk : k < M),
        limb B (polyEval X cs) (r * M + k) = limb B (cs[r]'hr) k := by
    intro cs hcs
    induction cs with
    | nil => intro r k hr; simp at hr
    | cons c rest ih =>
      intro r k hr hk
      have hc_lt : c < X := hcs c (List.mem_cons_self ..)
      have hrest_lt : ∀ x ∈ rest, x < X := fun x hx => hcs x (List.mem_cons_of_mem c hx)
      cases r with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, polyEval, List.getElem_cons_zero, limb]
        have hbk_le : b * (k + 1) ≤ b * M := Nat.mul_le_mul_left b hk
        let q' := B * 2 ^ (b * M - b * (k + 1))
        have hX_split : X = B ^ k * q' := by
          show 2 ^ (b * M) = (2 ^ b) ^ k * (2 ^ b * 2 ^ (b * M - b * (k + 1)))
          rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1
          have hms : b * (k + 1) = b * k + b := Nat.mul_succ b k; omega
        let Rest := polyEval X rest
        have hdiv : (c + X * Rest) / B ^ k = c / B ^ k + q' * Rest := by
          rw [hX_split, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos hB_pos)]
        change (c + X * Rest) / B ^ k % B = c / B ^ k % B
        rw [hdiv]
        have hq_div : B ∣ q' := ⟨2 ^ (b * M - b * (k + 1)), rfl⟩
        rcases hq_div with ⟨t, ht⟩
        rw [ht, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      | succ r =>
        simp only [polyEval, List.getElem_cons_succ]
        have hidx : (r + 1) * M + k = M + (r * M + k) := by rw [Nat.succ_mul]; omega
        rw [hidx]
        simp only [limb]
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hX_eq,
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt hc_lt, Nat.zero_add]
        exact ih hrest_lt r k (by simpa using hr) hk
  have hq_le : ∀ i : Fin N, q i ≤ D := by
    intro i
    let r := i.val / M
    let k := i.val % M
    have hr : r < R := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact i.isLt)
    have hk : k < M := Nat.mod_lt i.val hM_pos
    have hi_eq : i.val = r * M + k := by
      have := (Nat.div_add_mod i.val M).symm; rw [Nat.mul_comm] at this; exact this
    show limb B P i.val ≤ D
    rw [hi_eq, hlimb_poly As hAs_lt r k (by omega) hk]
    exact (hpair_props r hr).2.2.1 k hk
  have hq_sum : 2 * (∑ i : Fin N, q i) = N * D := by
    have hsum_split : (∑ i : Fin N, q i) =
        ∑ r ∈ Finset.range R, ∑ k ∈ Finset.range M, limb B (As.getD r 0) k := by
      rw [Fin.sum_univ_eq_sum_range (fun idx => limb B P idx) N]
      have hprod_sum : ∀ n, (∑ idx ∈ Finset.range (n * M), limb B P idx) =
          ∑ r ∈ Finset.range n, ∑ k ∈ Finset.range M, limb B P (r * M + k) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
      rw [hprod_sum R]
      apply Finset.sum_congr rfl; intro r hr
      have hr' : r < R := Finset.mem_range.mp hr
      apply Finset.sum_congr rfl; intro k hk
      rw [hlimb_poly As hAs_lt r k (by omega) (Finset.mem_range.mp hk)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r < As.length by omega), Option.getD_some]
    have hsum_Ss : (∑ r ∈ Finset.range R, ∑ k ∈ Finset.range M, limb B (As.getD r 0) k) = Ss.sum := by
      have h1 : ∀ (ls : List Nat), ls.sum = ∑ r ∈ Finset.range ls.length, ls.getD r 0 := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ih =>
          simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ',
                     List.getD_cons_zero, List.getD_cons_succ, ih]
          omega
      rw [h1 Ss, hSs_len]
      apply Finset.sum_congr rfl; intro r hr
      have hr' : r < R := Finset.mem_range.mp hr
      simp only [List.getD_eq_getElem?_getD,
                 List.getElem?_eq_getElem (show r < As.length by omega),
                 List.getElem?_eq_getElem (show r < Ss.length by omega), Option.getD_some]
      exact (hpair_props r hr').2.2.2.2
    rw [hsum_split, hsum_Ss]; exact hsum_eq
  let Q := polyEval X Bs
  have hP_eq : P = ∑ i : Fin N, q i * B ^ i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun idx => limb B P idx * B ^ idx) N]
    have hP_lt : P < B ^ N := by
      change polyEval X As < B ^ N
      rw [polyEval_eq_sum_getD, hAs_len]
      have hX_pow : B ^ N = X ^ R := by
        show B ^ (R * M) = X ^ R; rw [Nat.mul_comm, Nat.pow_mul, hX_eq]
      rw [hX_pow]
      have hgeo : ∀ n, n ≤ R → (∑ r ∈ Finset.range n, As.getD r 0 * X ^ r) < X ^ n := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          rw [Finset.sum_range_succ, Nat.pow_succ]
          have h1 := ih (by omega)
          have h2 : As.getD n 0 < X := by
            simp only [List.getD_eq_getElem?_getD,
                       List.getElem?_eq_getElem (show n < As.length by omega), Option.getD_some]
            exact hAs_lt _ (List.getElem_mem _)
          have h3 : As.getD n 0 * X ^ n + X ^ n = (As.getD n 0 + 1) * X ^ n := by ring
          have h4 : (As.getD n 0 + 1) * X ^ n ≤ X * X ^ n := Nat.mul_le_mul_right _ h2
          have h5 : X ^ n * X = X * X ^ n := Nat.mul_comm _ _
          omega
      exact hgeo R (Nat.le_refl R)
    exact eq_sum_limbs B hB_pos N P hP_lt
  let qrev : Fin N → Nat := fun j => D - q ⟨N - 1 - j.val, by omega⟩
  have hQ_eq : Q = ∑ j : Fin N, qrev j * B ^ j.val := by
    have hQ_lt : Q < B ^ N := by
      change polyEval X Bs < B ^ N
      rw [polyEval_eq_sum_getD, hBs_len]
      have hX_pow : B ^ N = X ^ R := by
        show B ^ (R * M) = X ^ R; rw [Nat.mul_comm, Nat.pow_mul, hX_eq]
      rw [hX_pow]
      have hgeo : ∀ n, n ≤ R → (∑ r ∈ Finset.range n, Bs.getD r 0 * X ^ r) < X ^ n := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          rw [Finset.sum_range_succ, Nat.pow_succ]
          have h1 := ih (by omega)
          have h2 : Bs.getD n 0 < X := by
            simp only [List.getD_eq_getElem?_getD,
                       List.getElem?_eq_getElem (show n < Bs.length by omega), Option.getD_some]
            exact hBs_lt _ (List.getElem_mem _)
          have h3 : Bs.getD n 0 * X ^ n + X ^ n = (Bs.getD n 0 + 1) * X ^ n := by ring
          have h4 : (Bs.getD n 0 + 1) * X ^ n ≤ X * X ^ n := Nat.mul_le_mul_right _ h2
          have h5 : X ^ n * X = X * X ^ n := Nat.mul_comm _ _
          omega
      exact hgeo R (Nat.le_refl R)
    rw [eq_sum_limbs B hB_pos N Q hQ_lt, ← Fin.sum_univ_eq_sum_range (fun idx => limb B Q idx * B ^ idx) N]
    apply Finset.sum_congr rfl; intro j _
    congr 1
    let r := j.val / M
    let k := j.val % M
    have hr : r < R := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact j.isLt)
    have hk : k < M := Nat.mod_lt j.val hM_pos
    have hj_eq : j.val = r * M + k := by
      have := (Nat.div_add_mod j.val M).symm; rw [Nat.mul_comm] at this; exact this
    have hrev_eq : N - 1 - j.val = (R - 1 - r) * M + (M - 1 - k) := by
      have h1 : (R - 1 - r) * M + (M - 1 - k) + (r * M + k) + 1 = R * M := by
        have h2 : (R - 1 - r) * M + r * M = (R - 1) * M := by rw [← Nat.add_mul]; congr 1; omega
        have h3 : (R - 1) * M + M = R * M := by
          have : R = (R - 1) + 1 := by omega
          conv_rhs => rw [this, Nat.add_mul, Nat.one_mul]
        omega
      have hN_eq : N = R * M := rfl
      omega
    have hk_rev : M - 1 - k < M := by omega
    have hr_rev : R - 1 - r < R := Nat.lt_of_le_of_lt (Nat.sub_le (R - 1) r) (Nat.sub_lt hR Nat.one_pos)
    rw [hj_eq, hlimb_poly Bs hBs_lt r k (by omega) hk]
    show limb B (Bs[r]'(by omega)) k = D - limb B P (N - 1 - j.val)
    rw [hrev_eq, hlimb_poly As hAs_lt (R - 1 - r) (M - 1 - k) (by rw [hAs_len]; exact hr_rev) hk_rev]
    have hrev := (hpair_props (R - 1 - r) hr_rev).2.2.2.1 (M - 1 - k) hk_rev
    have hidx_r : R - 1 - (R - 1 - r) = r := by omega
    have hidx_k : M - 1 - (M - 1 - k) = k := by omega
    simpa [hidx_r, hidx_k] using hrev
  have hT : ∀ k : ℤ, discreteOverlap N D q k ≤ T_max := by
    intro k
    by_cases hk : -(N : ℤ) < k ∧ k < (N : ℤ)
    · let t := ((N - 1 : ℤ) - k).toNat
      have ht_lt : t < 2 * N := by omega
      have ht_eq : (t : ℤ) = (N - 1 : ℤ) - k := by omega
      let c : Nat → Nat := fun s =>
        ∑ i : Fin N, ∑ j : Fin N, if i.val + j.val = s then q i * qrev j else 0
      have hc_lt : ∀ s < 2 * N, c s < B := by
        intro s _
        have hbound : c s ≤ N * (D * D) := by
          have hrow : ∀ i : Fin N, (∑ j : Fin N, if i.val + j.val = s then q i * qrev j else 0) ≤ D * D := by
            intro i
            by_cases hs : i.val ≤ s ∧ s - i.val < N
            · let j0 : Fin N := ⟨s - i.val, hs.2⟩
              rw [Finset.sum_eq_single j0]
              · simp only [j0, Nat.add_sub_of_le hs.1, ↓reduceIte]
                exact Nat.mul_le_mul (hq_le i) (Nat.sub_le D _)
              · intro j _ hne
                have : i.val + j.val ≠ s := by
                  intro heq; apply hne; ext; dsimp only [j0]; omega
                simp [this]
              · intro h; exact absurd (Finset.mem_univ j0) h
            · have : ∀ j : Fin N, i.val + j.val ≠ s := by intro j heq; exact hs ⟨by omega, by omega⟩
              simp [this]
          calc c s ≤ ∑ _i : Fin N, (D * D) := Finset.sum_le_sum (fun i _ => hrow i)
            _ = N * (D * D) := by simp
        exact Nat.lt_of_le_of_lt hbound hno_carry
      have hPQ_sum : P * Q = ∑ s ∈ Finset.range (2 * N), c s * B ^ s := by
        rw [hP_eq, hQ_eq, poly_mul_eq_conv_sum]
      have hct_eq : c t = limb B (P * Q) t := by
        rw [hPQ_sum, limb_sum_eq B (2 * N) hB_pos c hc_lt t ht_lt]
      have hdisc_eq : discreteOverlap N D q k = c t := by
        unfold discreteOverlap
        apply Finset.sum_congr rfl; intro i _
        refine Finset.sum_bij (fun j _ => ⟨N - 1 - j.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j1 _ j2 _ heq
          have hval : N - 1 - j1.val = N - 1 - j2.val := congrArg Fin.val heq
          ext; omega
        · intro j _
          exact ⟨⟨N - 1 - j.val, by omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
        · intro j _
          have hcond : ((j.val : ℤ) - (i.val : ℤ) = k) ↔ (i.val + (N - 1 - j.val) = t) := by omega
          have hqrev_val : qrev ⟨N - 1 - j.val, by omega⟩ = D - q j := by
            simp only [qrev]; congr 2; ext; simp; omega
          rw [hqrev_val]
          by_cases h1 : (j.val : ℤ) - (i.val : ℤ) = k
          · have h2 : i.val + (N - 1 - j.val) = t := hcond.mp h1
            simp only [h1, h2, ↓reduceIte]
          · have h2 : ¬ (i.val + (N - 1 - j.val) = t) := fun h => h1 (hcond.mpr h)
            simp only [h1, h2, ↓reduceIte]
      rw [hdisc_eq, hct_eq]
      exact hPQ_bound t
    · have hzero : discreteOverlap N D q k = 0 := by
        unfold discreteOverlap
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        have hne : (j.val : ℤ) - (i.val : ℤ) ≠ k := by omega
        simp [hne]
      rw [hzero]; exact Nat.zero_le _
  exact ⟨⟨measurable_stepFun N D q, stepFun_nonneg_le_one hN_pos hD q hq_le,
          fun t ht => stepFun_eq_zero_of_notMem hN_pos q ht,
          integral_stepFun hN_pos hD q hq_sum⟩,
         stepFun_overlap_le hN_pos hD q hq_le hT⟩

end Erdos36UpperBound

end
