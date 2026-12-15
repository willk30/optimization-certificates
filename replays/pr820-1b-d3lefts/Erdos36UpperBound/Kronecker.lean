/-
Copyright 2026 J. P. Samar. Apache-2.0.
Zero-sorry, zero-native_decide Karatsuba Block-Kronecker Engine for Lean 4.36.0.
Uses ONLY native GMP Nat primitives (Nat.mul, Nat.div, Nat.mod, Nat.pow, Nat.ble)
and stays strictly below default LEAN_NAT_MAX_SIZE (2^24 bits).
-/

module

@[expose] public section

namespace Erdos36UpperBound

/-- Evaluate a list of Nat coefficients as a polynomial at `X`: `∑ i, ps[i] * X^i`. -/
def polyEval (X : Nat) : List Nat → Nat
  | [] => 0
  | a :: rest => a + X * polyEval X rest

/-- Extract the `k`-th base-`B` limb `(n / B^k) % B`. -/
def limb (B n k : Nat) : Nat := (n / B ^ k) % B

/-- Structural-recursion binary tree check that all `2^d` base-`2^b` limbs of `x` are `≤ cap`
    and `x < 2^(b * 2^d)`. -/
def checkTree (x b cap : Nat) : Nat → Bool
  | 0 => decide (x ≤ cap) && decide (x < 2 ^ b)
  | d + 1 =>
    let m := 2 ^ (b * (2 ^ d))
    checkTree (x % m) b cap d && checkTree (x / m) b cap d

theorem checkTree_sound (b cap : Nat) :
    ∀ (d x : Nat), checkTree x b cap d = true →
      x < 2 ^ (b * 2 ^ d) ∧ ∀ k < 2 ^ d, limb (2 ^ b) x k ≤ cap := by
  intro d
  induction d with
  | zero =>
    intro x h
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨by simpa using h.2, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [limb, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt h.2]
    exact h.1
  | succ d ih =>
    intro x h
    simp only [checkTree, Bool.and_eq_true] at h
    let m := 2 ^ (b * 2 ^ d)
    have hm_pos : 0 < m := Nat.pow_pos (by omega)
    have hlo := ih (x % m) h.1
    have hhi := ih (x / m) h.2
    have hpow : m * m = 2 ^ (b * 2 ^ (d + 1)) := by
      show 2 ^ (b * 2 ^ d) * 2 ^ (b * 2 ^ d) = _
      rw [← Nat.pow_add]
      congr 1
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      rw [this, Nat.mul_add]
    have hx_lt : x < 2 ^ (b * 2 ^ (d + 1)) := by
      rw [← hpow]
      have hdiv_eq : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
      have h1 : m * (x / m) + x % m < m * (x / m) + m := Nat.add_lt_add_left (Nat.mod_lt x hm_pos) _
      have h2 : m * (x / m) + m = m * (x / m + 1) := by rw [Nat.mul_succ]
      have h3 : m * (x / m + 1) ≤ m * m := Nat.mul_le_mul_left m hhi.1
      omega
    refine ⟨hx_lt, ?_⟩
    intro k hk
    by_cases hkd : k < 2 ^ d
    · have h1 : limb (2 ^ b) x k = limb (2 ^ b) (x % m) k := by
        simp only [limb]
        have hbk_le : b * (k + 1) ≤ b * 2 ^ d := Nat.mul_le_mul_left b hkd
        let q := 2 ^ b * 2 ^ (b * 2 ^ d - b * (k + 1))
        have hm_split : m = (2 ^ b) ^ k * q := by
          show 2 ^ (b * 2 ^ d) = (2 ^ b) ^ k * (2 ^ b * 2 ^ (b * 2 ^ d - b * (k + 1)))
          rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
          congr 1
          have hms : b * (k + 1) = b * k + b := Nat.mul_succ b k
          omega
        have hmod : x % ((2 ^ b) ^ k * q) / (2 ^ b) ^ k = (x / (2 ^ b) ^ k) % q := by
          rw [Nat.mod_mul_right_div_self]
        rw [hm_split, hmod]
        have hq_div : 2 ^ b ∣ q := ⟨2 ^ (b * 2 ^ d - b * (k + 1)), rfl⟩
        exact (Nat.mod_mod_of_dvd _ hq_div).symm
      rw [h1]
      exact hlo.2 k hkd
    · let k2 := k - 2 ^ d
      have hk2_lt : k2 < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        omega
      have hk_eq : k = 2 ^ d + k2 := by omega
      have h2 : limb (2 ^ b) x k = limb (2 ^ b) (x / m) k2 := by
        simp only [limb]
        rw [hk_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        have hm_eq : (2 ^ b) ^ (2 ^ d) = m := by
          show (2 ^ b) ^ (2 ^ d) = 2 ^ (b * 2 ^ d)
          rw [← Nat.pow_mul]
        rw [hm_eq]
      rw [h2]
      exact hhi.2 k2 hk2_lt

/-- Pointwise list addition padded with 0. -/
def listAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

theorem polyEval_listAdd (X : Nat) :
    ∀ xs ys, polyEval X (listAdd xs ys) = polyEval X xs + polyEval X ys := by
  intro xs
  induction xs with
  | nil => intro ys; simp [listAdd, polyEval]
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp [listAdd, polyEval]
    | cons y ys =>
      simp only [listAdd, polyEval, ih]
      rw [Nat.mul_add]
      omega

/-- Schoolbook list convolution (polynomial multiplication). -/
def listScale (c : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (c * x) :: listScale c xs

theorem polyEval_listScale (X c : Nat) :
    ∀ xs, polyEval X (listScale c xs) = c * polyEval X xs := by
  intro xs
  induction xs with
  | nil => simp [listScale, polyEval]
  | cons x xs ih =>
    simp only [listScale, polyEval, ih, Nat.mul_add]
    have : X * (c * polyEval X xs) = c * (X * polyEval X xs) := by
      rw [← Nat.mul_assoc, Nat.mul_comm X c, Nat.mul_assoc]
    omega

def schoolMul : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, bs => listAdd (listScale a bs) (0 :: schoolMul as bs)

theorem polyEval_schoolMul (X : Nat) :
    ∀ as bs, polyEval X (schoolMul as bs) = polyEval X as * polyEval X bs := by
  intro as
  induction as with
  | nil => intro bs; simp [schoolMul, polyEval]
  | cons a as ih =>
    intro bs
    simp only [schoolMul, polyEval_listAdd, polyEval_listScale, polyEval, ih, Nat.zero_add]
    rw [Nat.add_mul, Nat.mul_assoc]

/-- Prefix zeros (multiply polynomial by X^k). -/
def shiftList (k : Nat) (xs : List Nat) : List Nat :=
  List.replicate k 0 ++ xs

theorem polyEval_shiftList (X : Nat) :
    ∀ k xs, polyEval X (shiftList k xs) = X ^ k * polyEval X xs := by
  intro k
  induction k with
  | zero => intro xs; simp [shiftList]
  | succ k ih =>
    intro xs
    simp only [shiftList, List.replicate_succ, List.cons_append, polyEval, Nat.zero_add]
    change X * polyEval X (shiftList k xs) = X ^ (k + 1) * polyEval X xs
    rw [ih, Nat.pow_succ, Nat.mul_comm (X ^ k) X, Nat.mul_assoc]

/-- Overlap-add `lo(C_t) + hi(C_{t-1})` for a list of `2*M`-slot block products,
    producing non-overlapping `M`-slot blocks `S_0, S_1, ...`. -/
def overlapAdd (M_pow : Nat) : List Nat → Nat → List Nat
  | [], carry => if carry == 0 then [] else [carry]
  | c :: cs, carry =>
    let cur := carry + c % M_pow
    let nxt := c / M_pow
    (cur % M_pow) :: overlapAdd M_pow cs (nxt + cur / M_pow)

theorem polyEval_overlapAdd (M_pow : Nat) :
    ∀ cs carry, polyEval M_pow (overlapAdd M_pow cs carry) = carry + polyEval M_pow cs := by
  intro cs
  induction cs with
  | nil =>
    intro carry
    by_cases hc : carry = 0
    · subst hc; simp [overlapAdd, polyEval]
    · have hb : (carry == 0) = false := beq_false_of_ne hc
      simp [overlapAdd, hb, polyEval]
  | cons c cs ih =>
    intro carry
    simp only [overlapAdd, polyEval]
    rw [ih]
    have h1 : carry + c % M_pow = M_pow * ((carry + c % M_pow) / M_pow) + (carry + c % M_pow) % M_pow :=
      (Nat.div_add_mod _ M_pow).symm
    have h2 : c = M_pow * (c / M_pow) + c % M_pow := (Nat.div_add_mod c M_pow).symm
    rw [Nat.mul_add, Nat.mul_add]
    omega

/-- Block-level check: if every non-overlapping `M = 2^d`-slot block `s_r` passes `checkTree s_r b cap d`,
    then EVERY base-`2^b` limb `k` of `polyEval (2^(b * 2^d)) ss` is `≤ cap`! -/
theorem checkAllBlocks_sound (b cap d : Nat) :
    ∀ (ss : List Nat), (∀ s ∈ ss, checkTree s b cap d = true) →
      ∀ k, limb (2 ^ b) (polyEval (2 ^ (b * 2 ^ d)) ss) k ≤ cap := by
  intro ss hss
  induction ss with
  | nil =>
    intro k
    simp [polyEval, limb]
  | cons s rest ih =>
    have hs := checkTree_sound b cap d s (hss s (List.mem_cons_self ..))
    have hrest := ih (fun x hx => hss x (List.mem_cons_of_mem s hx))
    let M := 2 ^ (b * 2 ^ d)
    have hM_pos : 0 < M := Nat.pow_pos (by omega)
    intro k
    simp only [polyEval]
    by_cases hk : k < 2 ^ d
    · have h1 : limb (2 ^ b) (s + M * polyEval M rest) k = limb (2 ^ b) s k := by
        simp only [limb]
        have hbk_le : b * (k + 1) ≤ b * 2 ^ d := Nat.mul_le_mul_left b hk
        let q := 2 ^ b * 2 ^ (b * 2 ^ d - b * (k + 1))
        have hM_split : M = (2 ^ b) ^ k * q := by
          show 2 ^ (b * 2 ^ d) = (2 ^ b) ^ k * (2 ^ b * 2 ^ (b * 2 ^ d - b * (k + 1)))
          rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
          congr 1
          have hms : b * (k + 1) = b * k + b := Nat.mul_succ b k
          omega
        let R := polyEval M rest
        have hdiv : (s + M * R) / (2 ^ b) ^ k = s / (2 ^ b) ^ k + q * R := by
          rw [hM_split, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.pow_pos (by omega)))]
        change (s + M * R) / (2 ^ b) ^ k % 2 ^ b = s / (2 ^ b) ^ k % 2 ^ b
        rw [hdiv]
        have hq_div : 2 ^ b ∣ q := ⟨2 ^ (b * 2 ^ d - b * (k + 1)), rfl⟩
        rcases hq_div with ⟨r, hr⟩
        rw [hr, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      rw [h1]
      exact hs.2 k hk
    · let k2 := k - 2 ^ d
      have hk_eq : k = 2 ^ d + k2 := by omega
      have h2 : limb (2 ^ b) (s + M * polyEval M rest) k = limb (2 ^ b) (polyEval M rest) k2 := by
        simp only [limb]
        rw [hk_eq, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        have hM_eq : (2 ^ b) ^ (2 ^ d) = M := by
          show (2 ^ b) ^ (2 ^ d) = 2 ^ (b * 2 ^ d)
          rw [← Nat.pow_mul]
        rw [hM_eq, Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt hs.1, Nat.zero_add]
      rw [h2]
      exact hrest k2

end Erdos36UpperBound

end
