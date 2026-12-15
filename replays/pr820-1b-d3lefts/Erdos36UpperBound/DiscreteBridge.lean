/-
Copyright 2026 J. P. Samar. Apache-2.0.
Discrete-to-Kronecker Bridge for Erdos Problem #36 (C_{1b}) Upper Bound.
Connects `verifyBlockPair` + `fermatMul` + `overlapAdd` + `checkAllBlocks`
directly to `stepFun_isValid` and `stepFun_overlap_le` in `StepBridge.lean`.
-/
module

public import Erdos36UpperBound.Kronecker
public import Erdos36UpperBound.FermatNTT
public import Erdos36UpperBound.StepBridge

@[expose] public section

namespace Erdos36UpperBound

open Erdos36UB

/-- Single-pass structural-recursion tree verifier for a pair of `2^d`-slot blocks `(x, y)`
    at slot width `b` bits: checks `x_k ≤ D` and `y_{2^d - 1 - k} = D - x_k`, returning `some (∑ x_k)`. -/
def verifyBlockPair (x y b D : Nat) : Nat → Option Nat
  | 0 => if x ≤ D && x + y == D then some x else none
  | d + 1 =>
    let s := b * 2 ^ d
    let xhi := x >>> s
    let xlo := x - (xhi <<< s)
    let yhi := y >>> s
    let ylo := y - (yhi <<< s)
    match verifyBlockPair xlo yhi b D d, verifyBlockPair xhi ylo b D d with
    | some s1, some s2 => some (s1 + s2)
    | _, _ => none

theorem verifyBlockPair_sound (b D : Nat) (hD : D < 2 ^ b) :
    ∀ (d x y S : Nat), verifyBlockPair x y b D d = some S →
      x < 2 ^ (b * 2 ^ d) ∧
      y < 2 ^ (b * 2 ^ d) ∧
      (∀ k < 2 ^ d, limb (2 ^ b) x k ≤ D) ∧
      (∀ k < 2 ^ d, limb (2 ^ b) y (2 ^ d - 1 - k) = D - limb (2 ^ b) x k) ∧
      (∑ k ∈ Finset.range (2 ^ d), limb (2 ^ b) x k) = S := by
  intro d
  induction d with
  | zero =>
    intro x y S h
    simp only [verifyBlockPair] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      injection h with hS
      have hx_lt : x < 2 ^ b := by omega
      have hy_lt : y < 2 ^ b := by omega
      refine ⟨by simpa using hx_lt, by simpa using hy_lt, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [limb, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx_lt]
        exact hcond.1
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Nat.pow_zero, Nat.sub_self, Nat.sub_zero, limb, Nat.div_one,
                   Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt]
        omega
      · simp only [Nat.pow_zero, Finset.range_one, Finset.sum_singleton, limb,
                   Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx_lt]
        exact hS
    · simp at h
  | succ d ih =>
    intro x y S h
    simp only [verifyBlockPair] at h
    let s := b * 2 ^ d
    let m := 2 ^ s
    have hm_pos : 0 < m := Nat.pow_pos (by omega)
    have hxlo_eq : x - (x >>> s) <<< s = x % m := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hdm : 2 ^ s * (x / 2 ^ s) + x % 2 ^ s = x := Nat.div_add_mod x (2 ^ s)
      rw [Nat.mul_comm] at hdm; dsimp only [m]; omega
    have hylo_eq : y - (y >>> s) <<< s = y % m := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hdm : 2 ^ s * (y / 2 ^ s) + y % 2 ^ s = y := Nat.div_add_mod y (2 ^ s)
      rw [Nat.mul_comm] at hdm; dsimp only [m]; omega
    have hxhi_eq : x >>> s = x / m := Nat.shiftRight_eq_div_pow x s
    have hyhi_eq : y >>> s = y / m := Nat.shiftRight_eq_div_pow y s
    cases h1 : verifyBlockPair (x - (x >>> s) <<< s) (y >>> s) b D d with
    | none => simp [s, h1] at h
    | some s1 =>
      cases h2 : verifyBlockPair (x >>> s) (y - (y >>> s) <<< s) b D d with
      | none => simp [s, h1, h2] at h
      | some s2 =>
        simp [s, h1, h2] at h
        rw [hxlo_eq, hyhi_eq] at h1
        rw [hxhi_eq, hylo_eq] at h2
        rcases ih (x % m) (y / m) s1 h1 with ⟨hxlo_lt, hyhi_lt, hxlo_le, hrev1, hsum1⟩
        rcases ih (x / m) (y % m) s2 h2 with ⟨hxhi_lt, hylo_lt, hxhi_le, hrev2, hsum2⟩
        have hpow : m * m = 2 ^ (b * 2 ^ (d + 1)) := by
          show 2 ^ (b * 2 ^ d) * 2 ^ (b * 2 ^ d) = _
          rw [← Nat.pow_add]; congr 1
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
          rw [this, Nat.mul_add]
        have hx_lt : x < 2 ^ (b * 2 ^ (d + 1)) := by
          rw [← hpow]
          have hdm : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
          have ha : m * (x / m) + x % m < m * (x / m) + m := Nat.add_lt_add_left (Nat.mod_lt x hm_pos) _
          have hb : m * (x / m) + m = m * (x / m + 1) := by rw [Nat.mul_succ]
          have hc : m * (x / m + 1) ≤ m * m := Nat.mul_le_mul_left m hxhi_lt
          omega
        have hy_lt : y < 2 ^ (b * 2 ^ (d + 1)) := by
          rw [← hpow]
          have hdm : y = m * (y / m) + y % m := (Nat.div_add_mod y m).symm
          have ha : m * (y / m) + y % m < m * (y / m) + m := Nat.add_lt_add_left (Nat.mod_lt y hm_pos) _
          have hb : m * (y / m) + m = m * (y / m + 1) := by rw [Nat.mul_succ]
          have hc : m * (y / m + 1) ≤ m * m := Nat.mul_le_mul_left m hyhi_lt
          omega
        have hlimb_lo : ∀ z k, k < 2 ^ d → limb (2 ^ b) z k = limb (2 ^ b) (z % m) k := by
          intro z k hk
          simp only [limb]
          have hbk_le : b * (k + 1) ≤ b * 2 ^ d := Nat.mul_le_mul_left b hk
          let q := 2 ^ b * 2 ^ (b * 2 ^ d - b * (k + 1))
          have hm_split : m = (2 ^ b) ^ k * q := by
            show 2 ^ (b * 2 ^ d) = (2 ^ b) ^ k * (2 ^ b * 2 ^ (b * 2 ^ d - b * (k + 1)))
            rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1
            have hms : b * (k + 1) = b * k + b := Nat.mul_succ b k
            omega
          rw [hm_split, Nat.mod_mul_right_div_self]
          exact (Nat.mod_mod_of_dvd _ ⟨2 ^ (b * 2 ^ d - b * (k + 1)), rfl⟩).symm
        have hlimb_hi : ∀ z k, 2 ^ d ≤ k → limb (2 ^ b) z k = limb (2 ^ b) (z / m) (k - 2 ^ d) := by
          intro z k hk
          simp only [limb]
          have hk_eq : k = 2 ^ d + (k - 2 ^ d) := by omega
          conv_lhs => rw [hk_eq]
          rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
          have hm_eq : (2 ^ b) ^ (2 ^ d) = m := by
            show (2 ^ b) ^ (2 ^ d) = 2 ^ (b * 2 ^ d); rw [← Nat.pow_mul]
          rw [hm_eq]
        have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        refine ⟨hx_lt, hy_lt, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkd : k < 2 ^ d
          · rw [hlimb_lo x k hkd]; exact hxlo_le k hkd
          · rw [hlimb_hi x k (by omega)]; exact hxhi_le (k - 2 ^ d) (by omega)
        · intro k hk
          by_cases hkd : k < 2 ^ d
          · rw [hlimb_lo x k hkd]
            have hhi_idx : 2 ^ d ≤ 2 ^ (d + 1) - 1 - k := by omega
            rw [hlimb_hi y (2 ^ (d + 1) - 1 - k) hhi_idx]
            have hsub : 2 ^ (d + 1) - 1 - k - 2 ^ d = 2 ^ d - 1 - k := by omega
            rw [hsub]; exact hrev1 k hkd
          · rw [hlimb_hi x k (by omega)]
            have hlo_idx : 2 ^ (d + 1) - 1 - k < 2 ^ d := by omega
            rw [hlimb_lo y (2 ^ (d + 1) - 1 - k) hlo_idx]
            have hsub : 2 ^ (d + 1) - 1 - k = 2 ^ d - 1 - (k - 2 ^ d) := by omega
            rw [hsub]; exact hrev2 (k - 2 ^ d) (by omega)
        · rw [h2d, Finset.sum_range_add, ← h]
          congr 1
          · rw [← hsum1]
            apply Finset.sum_congr rfl; intro k hk
            exact hlimb_lo x k (Finset.mem_range.mp hk)
          · rw [← hsum2]
            apply Finset.sum_congr rfl; intro k hk
            rw [hlimb_hi x (2 ^ d + k) (by omega), Nat.add_sub_cancel_left]

/-- Base-`B` polynomial reconstruction: if `x < B^n`, then `x = ∑ k ∈ range n, limb B x k * B^k`. -/
theorem eq_sum_limbs (B : Nat) (hB : 0 < B) :
    ∀ n x, x < B ^ n → x = ∑ k ∈ Finset.range n, limb B x k * B ^ k := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.pow_zero] at hx
    have hx0 : x = 0 := by omega
    simp [hx0]
  | succ n ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    simp only [limb, Nat.pow_zero, Nat.div_one, Nat.mul_one]
    have hdiv_lt : x / B < B ^ n := by
      rw [Nat.pow_succ'] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hrec := ih (x / B) hdiv_lt
    have hsum_eq : (∑ k ∈ Finset.range n, (x / B ^ (k + 1) % B) * B ^ (k + 1)) =
        B * (∑ k ∈ Finset.range n, limb B (x / B) k * B ^ k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [limb, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hsum_eq, ← hrec]
    exact (Nat.div_add_mod x B).symm

/-- Extract the `t`-th base-`B` limb from a no-carry base-`B` sum `∑ j ∈ range m, c j * B^j`. -/
theorem limb_sum_eq (B m : Nat) (hB : 0 < B) (c : Nat → Nat)
    (hc : ∀ j < m, c j < B) (t : Nat) (ht : t < m) :
    limb B (∑ j ∈ Finset.range m, c j * B ^ j) t = c t := by
  have hlt : ∀ n, n ≤ m → (∑ j ∈ Finset.range n, c j * B ^ j) < B ^ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, Nat.pow_succ]
      have h1 := ih (by omega)
      have h2 := hc n (by omega)
      have h3 : c n * B ^ n + B ^ n = (c n + 1) * B ^ n := by ring
      have h4 : (c n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ h2
      have h5 : B ^ n * B = B * B ^ n := Nat.mul_comm _ _
      omega
  have hsplit : (∑ j ∈ Finset.range m, c j * B ^ j) =
      (∑ j ∈ Finset.range t, c j * B ^ j) +
      B ^ t * (c t + B * (∑ j ∈ Finset.range (m - (t + 1)), c (t + 1 + j) * B ^ j)) := by
    have hm_eq : m = (t + 1) + (m - (t + 1)) := by omega
    conv_lhs => rw [hm_eq, Finset.sum_range_add, Finset.sum_range_succ]
    have hhi : (∑ x ∈ Finset.range (m - (t + 1)), c (t + 1 + x) * B ^ (t + 1 + x)) =
        B ^ t * (B * ∑ x ∈ Finset.range (m - (t + 1)), c (t + 1 + x) * B ^ x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Nat.pow_add, Nat.pow_succ]; ring
    rw [hhi]; ring
  simp only [limb]
  rw [hsplit]
  have hlo_lt : (∑ j ∈ Finset.range t, c j * B ^ j) < B ^ t := hlt t (by omega)
  have hBt_pos : 0 < B ^ t := Nat.pow_pos hB
  rw [Nat.add_mul_div_left _ _ hBt_pos, Nat.div_eq_of_lt hlo_lt, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc t ht)]

/-- Product of two `N`-term base-`B` polynomials equals the discrete convolution polynomial. -/
theorem poly_mul_eq_conv_sum (B N : Nat) (a b : Fin N → Nat) :
    (∑ i : Fin N, a i * B ^ i.val) * (∑ j : Fin N, b j * B ^ j.val) =
    ∑ t ∈ Finset.range (2 * N),
      (∑ i : Fin N, ∑ j : Fin N, if i.val + j.val = t then a i * b j else 0) * B ^ t := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hinner : ∀ i : Fin N, ∀ j : Fin N,
      a i * B ^ i.val * (b j * B ^ j.val) =
      ∑ t ∈ Finset.range (2 * N), (if i.val + j.val = t then a i * b j else 0) * B ^ t := by
    intro i j
    have hij : i.val + j.val ∈ Finset.range (2 * N) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (i.val + j.val)]
    · simp only [↓reduceIte, Nat.pow_add]; ring
    · intro t _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hij h
  simp_rw [hinner]
  have hswap : ∀ i : Fin N,
      (∑ j : Fin N, ∑ t ∈ Finset.range (2 * N), (if i.val + j.val = t then a i * b j else 0) * B ^ t) =
      ∑ t ∈ Finset.range (2 * N), ∑ j : Fin N, (if i.val + j.val = t then a i * b j else 0) * B ^ t :=
    fun i => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]

/-- Bound on `schoolMul` entries when every element of `as, bs` is `< M_bound`. -/
theorem schoolMul_mem_lt (M_bound : Nat) :
    ∀ as bs, (∀ a ∈ as, a < M_bound) → (∀ b ∈ bs, b < M_bound) →
      ∀ c ∈ schoolMul as bs, c ≤ as.length * (M_bound * M_bound) := by
  have hadd_le : ∀ (A B : Nat) xs ys, (∀ x ∈ xs, x ≤ A) → (∀ y ∈ ys, y ≤ B) →
      ∀ z ∈ listAdd xs ys, z ≤ A + B := by
    intro A B xs
    induction xs with
    | nil => intro ys _ hy z hz; exact Nat.le_trans (hy z hz) (Nat.le_add_left B A)
    | cons x xs ih =>
      intro ys hx hy z hz
      cases ys with
      | nil => exact Nat.le_trans (hx z hz) (Nat.le_add_right A B)
      | cons y ys =>
        simp only [listAdd, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Nat.add_le_add (hx x (List.mem_cons_self ..)) (hy y (List.mem_cons_self ..))
        · exact ih ys (fun u hu => hx u (List.mem_cons_of_mem x hu))
                      (fun u hu => hy u (List.mem_cons_of_mem y hu)) z hz
  intro as
  induction as with
  | nil => intro bs _ _ c hc; simp [schoolMul] at hc
  | cons a as ih =>
    intro bs ha hb c hc
    simp only [schoolMul, List.length_cons] at hc ⊢
    have ha0 : a < M_bound := ha a (List.mem_cons_self ..)
    have hsc : ∀ bs', (∀ b ∈ bs', b < M_bound) → ∀ x ∈ listScale a bs', x ≤ M_bound * M_bound := by
      intro bs'
      induction bs' with
      | nil => intro _ x hx; simp [listScale] at hx
      | cons b bs' ihb =>
        intro hb' x hx
        simp only [listScale, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Nat.mul_le_mul (Nat.le_of_lt ha0) (Nat.le_of_lt (hb' b (List.mem_cons_self ..)))
        · exact ihb (fun y hy => hb' y (List.mem_cons_of_mem b hy)) x hx
    have htail : ∀ x ∈ (0 :: schoolMul as bs), x ≤ as.length * (M_bound * M_bound) := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.zero_le _
      · exact ih bs (fun y hy => ha y (List.mem_cons_of_mem a hy)) hb x hx
    have hres := hadd_le (M_bound * M_bound) (as.length * (M_bound * M_bound))
      (listScale a bs) (0 :: schoolMul as bs) (hsc bs hb) htail c hc
    have : M_bound * M_bound + as.length * (M_bound * M_bound) = (as.length + 1) * (M_bound * M_bound) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

/-- Master Block-Kronecker-Fermat Certificate Theorem:
    Given `R` blocks `As` and `R` blocks `Bs` (each `M = 2^d` slots of `b` bits, `N = R * M`),
    if:
    1. Every paired block `(As[r], Bs[R - 1 - r])` passes `verifyBlockPair` with sum `S_r`,
    2. `2 * ∑ S_r = N * D`,
    3. `overlapAdd X (fermatMul K L step As Bs) 0` passes `checkAllBlocks` at cap `T_max`,
    then `stepFun N D q` is a valid Erdős #36 witness with `OverlapInt ≤ 2 * T_max / (N * D^2)`! -/
theorem master_fermat_certificate
    (b d R D T_max K L step : Nat)
    (hR : 0 < R) (hD : 0 < D) (hDb : D < 2 ^ b)
    (hK : 0 < K) (hL : 1 ≤ L) (hroot : (step * 2 ^ (L - 1)) % (2 * K) = K)
    (hR_len : 2 * R ≤ 2 ^ L)
    (hno_carry : R * 2 ^ d * (D * D) < 2 ^ b)
    (hFermat_bound : R * (2 ^ (b * 2 ^ d) * 2 ^ (b * 2 ^ d)) < 2 ^ K + 1)
    (As Bs : List Nat) (Ss : List Nat)
    (hAs_len : As.length = R) (hBs_len : Bs.length = R) (hSs_len : Ss.length = R)
    (hpairs : ∀ (r : Nat) (hr : r < R),
      verifyBlockPair (As[r]'(by omega)) (Bs[R - 1 - r]'(by omega)) b D d =
        some (Ss[r]'(by omega)))
    (hsum_eq : 2 * Ss.sum = R * 2 ^ d * D)
    (hcheck : ∀ s ∈ overlapAdd (2 ^ (b * 2 ^ d)) (fermatMul K L step As Bs) 0,
      checkTree s b T_max d = true) :
    let N := R * 2 ^ d
    let P := polyEval (2 ^ (b * 2 ^ d)) As
    let q : Fin N → Nat := fun i => limb (2 ^ b) P i.val
    IsValidWitness (stepFun N D q) ∧
    ∀ x : ℝ, OverlapInt (stepFun N D q) x ≤ (2 * (T_max : ℝ)) / ((N : ℝ) * (D : ℝ) ^ 2) := by
  intro N P q
  let M := 2 ^ d
  let B := 2 ^ b
  let X := 2 ^ (b * M)
  have hB_pos : 0 < B := Nat.pow_pos (by omega)
  have hM_pos : 0 < M := Nat.pow_pos (by omega)
  have hN_pos : 0 < N := Nat.mul_pos hR hM_pos
  have hX_eq : B ^ M = X := by
    show (2 ^ b) ^ (2 ^ d) = 2 ^ (b * 2 ^ d); rw [← Nat.pow_mul]
  -- Extract per-block properties from verifyBlockPair_sound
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
  -- Helper: polyEval X cs = ∑ r ∈ range cs.length, cs.getD r 0 * X^r
  have hpoly_sum : ∀ (cs : List Nat),
      polyEval X cs = ∑ r ∈ Finset.range cs.length, cs.getD r 0 * X ^ r := by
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
  -- Helper: limb extraction from polyEval X cs when each c_r < X = B^M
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
  -- 1. Pointwise bound: ∀ i : Fin N, q i ≤ D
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
  -- 2. Sum = N * D / 2 (i.e. 2 * ∑ i : Fin N, q i = N * D)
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
  -- 3. Express P and Q as sums over Fin N
  let Q := polyEval X Bs
  have hP_eq : P = ∑ i : Fin N, q i * B ^ i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun idx => limb B P idx * B ^ idx) N]
    have hP_lt : P < B ^ N := by
      change polyEval X As < B ^ N
      rw [hpoly_sum As, hAs_len]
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
      rw [hpoly_sum Bs, hBs_len]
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
  -- 4. Product identity via FermatNTT + overlapAdd + checkAllBlocks
  have hPQ_bound : ∀ t, limb B (P * Q) t ≤ T_max := by
    have hRXX_lt : R * (X * X) < 2 ^ K + 1 := hFermat_bound
    have hAs_K : ∀ a ∈ As, a < 2 ^ K + 1 := by
      intro a ha
      have h1 : a < X := hAs_lt a ha
      have h2 : X ≤ R * (X * X) := by
        have hX1 : 1 ≤ X := Nat.pow_pos (by omega)
        have hXX : X ≤ X * X := Nat.le_mul_of_pos_right X hX1
        exact Nat.le_trans hXX (Nat.le_mul_of_pos_left _ hR)
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_of_lt hRXX_lt))
    have hBs_K : ∀ b' ∈ Bs, b' < 2 ^ K + 1 := by
      intro b' hb'
      have h1 : b' < X := hBs_lt b' hb'
      have h2 : X ≤ R * (X * X) := by
        have hX1 : 1 ≤ X := Nat.pow_pos (by omega)
        have hXX : X ≤ X * X := Nat.le_mul_of_pos_right X hX1
        exact Nat.le_trans hXX (Nat.le_mul_of_pos_left _ hR)
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_of_lt hRXX_lt))
    have hcs_K : ∀ c ∈ schoolMul As Bs, c < 2 ^ K + 1 := by
      intro c hc
      have h1 := schoolMul_mem_lt X As Bs hAs_lt hBs_lt c hc
      rw [hAs_len] at h1
      exact Nat.lt_of_le_of_lt h1 hRXX_lt
    have hferm : polyEval X (fermatMul K L step As Bs) = P * Q :=
      polyEval_fermatMul K L step X hK hL hroot As Bs (by omega) hAs_K hBs_K hcs_K
    have hov : polyEval X (overlapAdd X (fermatMul K L step As Bs) 0) = P * Q := by
      rw [polyEval_overlapAdd, Nat.zero_add, hferm]
    intro t
    rw [← hov]
    exact checkAllBlocks_sound b T_max d _ hcheck t
  -- 5. Discrete overlap bound ∀ k : ℤ, discreteOverlap N D q k ≤ T_max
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
        -- Reindex j ↦ N - 1 - j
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
            simp only [qrev]
            congr 2; ext; simp; omega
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

/-- Untrusted fast unpacker: expands a `51`-bit-per-slot packed `2^d`-slot `Nat`
    into a `126`-bit-per-slot `Nat`. (Verified formally downstream by `verifyBlockPair`!) -/
def unpack51to126 (x : Nat) : Nat → Nat
  | 0 => x
  | d + 1 =>
    let sIn := 51 * 2 ^ d
    let sOut := 126 * 2 ^ d
    let hi := x >>> sIn
    let lo := x - (hi <<< sIn)
    unpack51to126 lo d + (unpack51to126 hi d <<< sOut)

/-- Untrusted fast complement-reverser: expands a `51`-bit-per-slot `2^d`-slot `Nat`
    into the reversed complement `D - x_k` at `126` bits per slot.
    (Verified formally downstream by `verifyBlockPair`!) -/
def compRev51to126 (x D : Nat) : Nat → Nat
  | 0 => D - x
  | d + 1 =>
    let sIn := 51 * 2 ^ d
    let sOut := 126 * 2 ^ d
    let hi := x >>> sIn
    let lo := x - (hi <<< sIn)
    compRev51to126 hi D d + (compRev51to126 lo D d <<< sOut)

end Erdos36UpperBound

end
