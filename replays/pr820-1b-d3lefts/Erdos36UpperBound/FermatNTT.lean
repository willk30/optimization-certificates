/-
Copyright 2026 J. P. Samar. Apache-2.0.
Zero-sorry, zero-native_decide Fermat-Ring Schönhage-Strassen NTT for Lean 4.36.0.
Computes exact polynomial convolution of `List Nat` over `Z / (2^K + 1) Z` using ONLY
native GMP `Nat` primitives (`<<<`, `>>>`, `*`, `%`, `+`, `-`).
-/
module

public import Erdos36UpperBound.Kronecker

@[expose] public section

namespace Erdos36UpperBound

/-- Modular addition mod `P` (assuming `a < P`, `b < P`). -/
def addMod (P a b : Nat) : Nat :=
  let c := a + b
  if P ≤ c then c - P else c

/-- Modular subtraction mod `P` (assuming `a < P`, `b < P`). -/
def subMod (P a b : Nat) : Nat :=
  if b ≤ a then a - b else a + P - b

/-- Fast exact `(x * 2^j) % (2^K + 1)` using native GMP bit-shifts (`<<<`, `>>>`). -/
def shiftMod (K x j : Nat) : Nat :=
  let P := 2 ^ K + 1
  let j' := j % (2 * K)
  if j' == 0 then x % P
  else if j' < K then
    let s := K - j'
    let hi := x >>> s
    let lo := x - (hi <<< s)
    subMod P (lo <<< j') hi
  else
    let j2 := j' - K
    let s := K - j2
    let hi := x >>> s
    let lo := x - (hi <<< s)
    subMod P hi (lo <<< j2)

theorem addMod_lt {P a b : Nat} (ha : a < P) (hb : b < P) : addMod P a b < P := by
  unfold addMod
  dsimp only
  split <;> omega

theorem addMod_mod {P a b : Nat} (ha : a < P) (hb : b < P) :
    addMod P a b % P = (a + b) % P := by
  unfold addMod
  dsimp only
  split
  · rename_i h
    have hlt : a + b - P < P := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq : a + b = (a + b - P) + P := by omega
    have h2 : (a + b) % P = ((a + b - P) + P) % P := congrArg (· % P) heq
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · rfl

theorem subMod_lt {P a b : Nat} (ha : a < P) (hb : b < P) : subMod P a b < P := by
  unfold subMod
  split <;> omega

theorem subMod_add_mod {P a b : Nat} (ha : a < P) (hb : b < P) :
    (subMod P a b + b) % P = a % P := by
  unfold subMod
  split
  · rename_i h
    have heq : a - b + b = a := by omega
    rw [heq]
  · rename_i h
    have heq : a + P - b + b = a + P := by omega
    rw [heq, Nat.add_mod_right]

/-- Cancellation of addition mod `P`. -/
theorem mod_eq_of_add_mod_eq {P x y z : Nat} (hP : 0 < P)
    (h : (x + z) % P = (y + z) % P) : x % P = y % P := by
  have hx : x % P < P := Nat.mod_lt x hP
  have hy : y % P < P := Nat.mod_lt y hP
  have hz : z % P < P := Nat.mod_lt z hP
  rw [Nat.add_mod x z P, Nat.add_mod y z P] at h
  have h1 : (x % P + z % P) % P = if x % P + z % P < P then x % P + z % P else x % P + z % P - P := by
    split
    · rename_i hlt; exact Nat.mod_eq_of_lt hlt
    · rename_i hge
      have hlt : x % P + z % P - P < P := by omega
      have heq : x % P + z % P = (x % P + z % P - P) + P := by omega
      have h3 : (x % P + z % P) % P = ((x % P + z % P - P) + P) % P := congrArg (· % P) heq
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have h2 : (y % P + z % P) % P = if y % P + z % P < P then y % P + z % P else y % P + z % P - P := by
    split
    · rename_i hlt; exact Nat.mod_eq_of_lt hlt
    · rename_i hge
      have hlt : y % P + z % P - P < P := by omega
      have heq : y % P + z % P = (y % P + z % P - P) + P := by omega
      have h3 : (y % P + z % P) % P = ((y % P + z % P - P) + P) % P := congrArg (· % P) heq
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  rw [h1, h2] at h
  split at h <;> split at h <;> omega

theorem two_pow_two_mul_mod (K : Nat) : 2 ^ (2 * K) % (2 ^ K + 1) = 1 % (2 ^ K + 1) := by
  have hpos : 0 < 2 ^ K := Nat.pow_pos (by omega)
  have hmul : 2 ^ (2 * K) = (2 ^ K - 1) * (2 ^ K + 1) + 1 := by
    rw [Nat.two_mul, Nat.pow_add]
    have h1 : (2 ^ K - 1) * (2 ^ K + 1) + 1 = (2 ^ K - 1) * 2 ^ K + (2 ^ K - 1) + 1 := by
      rw [Nat.mul_add, Nat.mul_one]
    have h2 : (2 ^ K - 1) * 2 ^ K + 2 ^ K = 2 ^ K * 2 ^ K := by
      have h3 : ((2 ^ K - 1) + 1) * 2 ^ K = 2 ^ K * 2 ^ K := congrArg (· * 2 ^ K) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h3
      exact h3
    omega
  rw [hmul, Nat.mul_comm, Nat.mul_add_mod]

theorem pow_two_mod_period (K j : Nat) (hK : 0 < K) :
    2 ^ j % (2 ^ K + 1) = 2 ^ (j % (2 * K)) % (2 ^ K + 1) := by
  have hdiv : j = (2 * K) * (j / (2 * K)) + j % (2 * K) := (Nat.div_add_mod j (2 * K)).symm
  have hsplit : 2 ^ j = (2 ^ (2 * K)) ^ (j / (2 * K)) * 2 ^ (j % (2 * K)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, ← hdiv]
  rw [hsplit, Nat.mul_mod]
  have hpow1 : ∀ q, (2 ^ (2 * K)) ^ q % (2 ^ K + 1) = 1 % (2 ^ K + 1) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih, two_pow_two_mul_mod, ← Nat.mul_mod, Nat.mul_one]
  rw [hpow1, ← Nat.mul_mod, Nat.one_mul]

theorem shiftMod_lt {K x j : Nat} (hK : 0 < K) (hx : x < 2 ^ K + 1) :
    shiftMod K x j < 2 ^ K + 1 := by
  unfold shiftMod
  dsimp only
  split
  · exact Nat.mod_lt x (by omega)
  · split
    · rename_i hne hlt
      have hlo : x - (x >>> (K - j % (2 * K))) <<< (K - j % (2 * K)) < 2 ^ (K - j % (2 * K)) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hdm := Nat.div_add_mod x (2 ^ (K - j % (2 * K)))
        have hm := Nat.mod_lt x (Nat.pow_pos (a := 2) (n := K - j % (2 * K)) (by omega))
        rw [Nat.mul_comm] at hdm; omega
      have h1 : (x - (x >>> (K - j % (2 * K))) <<< (K - j % (2 * K))) <<< (j % (2 * K)) < 2 ^ K + 1 := by
        rw [Nat.shiftLeft_eq]
        have hmul : (x - (x >>> (K - j % (2 * K))) <<< (K - j % (2 * K))) * 2 ^ (j % (2 * K)) <
            2 ^ (K - j % (2 * K)) * 2 ^ (j % (2 * K)) :=
          Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos (by omega))
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at hmul
        omega
      have h2 : x >>> (K - j % (2 * K)) < 2 ^ K + 1 := by
        rw [Nat.shiftRight_eq_div_pow]
        have : x / 2 ^ (K - j % (2 * K)) ≤ x := Nat.div_le_self x _
        omega
      exact subMod_lt h1 h2
    · rename_i hne hge
      have hj_lt : j % (2 * K) < 2 * K := Nat.mod_lt j (by omega)
      have hj2_lt : j % (2 * K) - K < K := by omega
      have hlo : x - (x >>> (K - (j % (2 * K) - K))) <<< (K - (j % (2 * K) - K)) <
          2 ^ (K - (j % (2 * K) - K)) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hdm := Nat.div_add_mod x (2 ^ (K - (j % (2 * K) - K)))
        have hm := Nat.mod_lt x (Nat.pow_pos (a := 2) (n := K - (j % (2 * K) - K)) (by omega))
        rw [Nat.mul_comm] at hdm; omega
      have h1 : (x - (x >>> (K - (j % (2 * K) - K))) <<< (K - (j % (2 * K) - K))) <<< (j % (2 * K) - K) <
          2 ^ K + 1 := by
        rw [Nat.shiftLeft_eq]
        have hmul : (x - (x >>> (K - (j % (2 * K) - K))) <<< (K - (j % (2 * K) - K))) * 2 ^ (j % (2 * K) - K) <
            2 ^ (K - (j % (2 * K) - K)) * 2 ^ (j % (2 * K) - K) :=
          Nat.mul_lt_mul_of_pos_right hlo (Nat.pow_pos (by omega))
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at hmul
        omega
      have h2 : x >>> (K - (j % (2 * K) - K)) < 2 ^ K + 1 := by
        rw [Nat.shiftRight_eq_div_pow]
        have : x / 2 ^ (K - (j % (2 * K) - K)) ≤ x := Nat.div_le_self x _
        omega
      exact subMod_lt h2 h1

theorem shiftMod_mod {K x j : Nat} (hK : 0 < K) (hx : x < 2 ^ K + 1) :
    shiftMod K x j % (2 ^ K + 1) = (x * 2 ^ j) % (2 ^ K + 1) := by
  have hP : 0 < 2 ^ K + 1 := by omega
  have hper : (x * 2 ^ j) % (2 ^ K + 1) = (x * 2 ^ (j % (2 * K))) % (2 ^ K + 1) := by
    rw [Nat.mul_mod, pow_two_mod_period K j hK, ← Nat.mul_mod]
  rw [hper]
  unfold shiftMod
  dsimp only
  split
  · rename_i h0
    have hj0 : j % (2 * K) = 0 := by simpa using h0
    rw [hj0, Nat.pow_zero, Nat.mul_one, Nat.mod_mod]
  · split
    · rename_i hne hlt
      let j' := j % (2 * K)
      let s := K - j'
      let hi := x >>> s
      let lo := x - (hi <<< s)
      have hx_eq : x = lo + hi * 2 ^ s := by
        change x = (x - (x >>> s) <<< s) + (x >>> s) * 2 ^ s
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hdm := Nat.div_add_mod x (2 ^ s)
        rw [Nat.mul_comm] at hdm; omega
      have hlo_lt : lo < 2 ^ s := by
        change x - (x >>> s) <<< s < 2 ^ s
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hdm := Nat.div_add_mod x (2 ^ s)
        have hm := Nat.mod_lt x (Nat.pow_pos (a := 2) (n := s) (by omega))
        rw [Nat.mul_comm] at hdm; omega
      have h1 : lo <<< j' < 2 ^ K + 1 := by
        rw [Nat.shiftLeft_eq]
        have hmul : lo * 2 ^ j' < 2 ^ s * 2 ^ j' :=
          Nat.mul_lt_mul_of_pos_right hlo_lt (Nat.pow_pos (by omega))
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at hmul
        omega
      have h2 : hi < 2 ^ K + 1 := by
        change x >>> s < 2 ^ K + 1
        rw [Nat.shiftRight_eq_div_pow]
        have : x / 2 ^ s ≤ x := Nat.div_le_self x _
        omega
      apply mod_eq_of_add_mod_eq hP (z := hi)
      rw [subMod_add_mod h1 h2, Nat.shiftLeft_eq]
      have hkey : x * 2 ^ (j % (2 * K)) + hi = lo * 2 ^ j' + hi * (2 ^ K + 1) := by
        have hmul_x : x * 2 ^ j' = (lo + hi * 2 ^ s) * 2 ^ j' := congrArg (· * 2 ^ j') hx_eq
        change x * 2 ^ j' + hi = _
        rw [hmul_x, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hkey, Nat.add_mul_mod_self_right]
    · rename_i hne hge
      have hj_lt : j % (2 * K) < 2 * K := Nat.mod_lt j (by omega)
      let j2 := j % (2 * K) - K
      let s := K - j2
      let hi := x >>> s
      let lo := x - (hi <<< s)
      have hj_eq : j % (2 * K) = j2 + K := by omega
      have hx_eq : x = lo + hi * 2 ^ s := by
        change x = (x - (x >>> s) <<< s) + (x >>> s) * 2 ^ s
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hdm := Nat.div_add_mod x (2 ^ s)
        rw [Nat.mul_comm] at hdm; omega
      have hlo_lt : lo < 2 ^ s := by
        change x - (x >>> s) <<< s < 2 ^ s
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
        have hdm := Nat.div_add_mod x (2 ^ s)
        have hm := Nat.mod_lt x (Nat.pow_pos (a := 2) (n := s) (by omega))
        rw [Nat.mul_comm] at hdm; omega
      have h1 : lo <<< j2 < 2 ^ K + 1 := by
        rw [Nat.shiftLeft_eq]
        have hmul : lo * 2 ^ j2 < 2 ^ s * 2 ^ j2 :=
          Nat.mul_lt_mul_of_pos_right hlo_lt (Nat.pow_pos (by omega))
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at hmul
        omega
      have h2 : hi < 2 ^ K + 1 := by
        change x >>> s < 2 ^ K + 1
        rw [Nat.shiftRight_eq_div_pow]
        have : x / 2 ^ s ≤ x := Nat.div_le_self x _
        omega
      apply mod_eq_of_add_mod_eq hP (z := lo * 2 ^ j2)
      have hsub := subMod_add_mod h2 h1
      rw [Nat.shiftLeft_eq] at hsub
      change (subMod (2 ^ K + 1) hi (lo <<< j2) + lo * 2 ^ j2) % (2 ^ K + 1) = _
      rw [Nat.shiftLeft_eq, hsub]
      have hkey : x * 2 ^ (j % (2 * K)) + lo * 2 ^ j2 =
          hi * 2 ^ (2 * K) + lo * 2 ^ j2 * (2 ^ K + 1) := by
        have hmul_x : x * 2 ^ (j2 + K) = (lo + hi * 2 ^ s) * 2 ^ (j2 + K) :=
          congrArg (· * 2 ^ (j2 + K)) hx_eq
        have hpow_j2K : 2 ^ s * 2 ^ (j2 + K) = 2 ^ (2 * K) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hj_eq, hmul_x, Nat.add_mul, Nat.mul_assoc hi, hpow_j2K, Nat.pow_add,
            ← Nat.mul_assoc lo, Nat.mul_add (lo * 2 ^ j2), Nat.mul_one]
        omega
      rw [hkey, Nat.add_mul_mod_self_right, Nat.mul_mod,
          two_pow_two_mul_mod, ← Nat.mul_mod, Nat.mul_one]

/-- Helper: zip two lists with index `idx`. -/
def zipIdxWith (f : Nat → Nat → Nat → Nat) : Nat → List Nat → List Nat → List Nat
  | _, [], _ => []
  | _, _, [] => []
  | i, a :: as, b :: bs => f i a b :: zipIdxWith f (i + 1) as bs

/-- DIF Radix-2 Fermat-Ring NTT (outputs in bit-reversed order). -/
def ntt (K : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, xs => xs
  | L + 1, step, xs =>
    let P := 2 ^ K + 1
    let half := 2 ^ L
    let lo := xs.take half
    let hi := xs.drop half
    let u := List.zipWith (addMod P) lo hi
    let v := zipIdxWith (fun i a b => shiftMod K (subMod P a b) (i * step)) 0 lo hi
    ntt K L (2 * step) u ++ ntt K L (2 * step) v

/-- DIT Radix-2 Fermat-Ring INTT (exact inverse of `ntt`, scaled by `2^L`). -/
def intt (K : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, xs => xs
  | L + 1, step, xs =>
    let P := 2 ^ K + 1
    let half := 2 ^ L
    let u := intt K L (2 * step) (xs.take half)
    let v := intt K L (2 * step) (xs.drop half)
    let w := zipIdxWith (fun i a b =>
      let tw := shiftMod K b (2 * K - (i * step) % (2 * K))
      addMod P a tw) 0 u v
    let z := zipIdxWith (fun i a b =>
      let tw := shiftMod K b (2 * K - (i * step) % (2 * K))
      subMod P a tw) 0 u v
    w ++ z

/-- Pad a list with zeros to length `n`. -/
def padZeros (n : Nat) (xs : List Nat) : List Nat :=
  xs ++ List.replicate (n - xs.length) 0

/-- Full Fermat-Ring NTT convolution of two lists `as, bs` modulo `2^K + 1`,
    returning a list of length `2^L`. -/
def fermatMul (K L step : Nat) (as bs : List Nat) : List Nat :=
  let P := 2 ^ K + 1
  let n := 2 ^ L
  let ahat := ntt K L step (padZeros n as)
  let bhat := ntt K L step (padZeros n bs)
  let chat := List.zipWith (fun a b => (a * b) % P) ahat bhat
  let raw := intt K L step chat
  let invShift := 2 * K - L % (2 * K)
  raw.map (fun c => shiftMod K c invShift)

end Erdos36UpperBound

/-! ### Correctness of Fermat-Ring NTT (`fermatMul` = `schoolMul`) -/

namespace Erdos36UpperBound

def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, j =>
    if j < 2 ^ L then 2 * bitRev L j
    else 2 * bitRev L (j - 2 ^ L) + 1

theorem zipIdxWith_length (f : Nat → Nat → Nat → Nat) :
    ∀ k xs ys, (zipIdxWith f k xs ys).length = min xs.length ys.length := by
  intro k xs
  induction xs generalizing k with
  | nil => intro ys; simp [zipIdxWith]
  | cons a as ih =>
    intro ys
    cases ys with
    | nil => simp [zipIdxWith]
    | cons b bs =>
      simp only [zipIdxWith, List.length_cons, ih]
      omega

theorem zipIdxWith_getElem (f : Nat → Nat → Nat → Nat) :
    ∀ k xs ys (i : Nat) (hi : i < (zipIdxWith f k xs ys).length),
      (zipIdxWith f k xs ys)[i]'hi =
        f (k + i) (xs[i]'(by rw [zipIdxWith_length] at hi; omega))
                  (ys[i]'(by rw [zipIdxWith_length] at hi; omega)) := by
  intro k xs
  induction xs generalizing k with
  | nil => intro ys i hi; simp [zipIdxWith] at hi
  | cons a as ih =>
    intro ys i hi
    cases ys with
    | nil => simp [zipIdxWith] at hi
    | cons b bs =>
      cases i with
      | zero => simp [zipIdxWith]
      | succ i =>
        simp only [zipIdxWith, List.getElem_cons_succ]
        rw [ih (k + 1) bs i]
        congr 1; omega

theorem ntt_length (K : Nat) :
    ∀ L step xs, xs.length = 2 ^ L → (ntt K L step xs).length = 2 ^ L := by
  intro L
  induction L with
  | zero => intro step xs h; simpa [ntt] using h
  | succ L ih =>
    intro step xs h
    simp only [ntt, List.length_append]
    have hlo : (xs.take (2 ^ L)).length = 2 ^ L := by
      rw [List.length_take, h]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hhi : (xs.drop (2 ^ L)).length = 2 ^ L := by
      rw [List.length_drop, h]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hu : (List.zipWith (addMod (2 ^ K + 1)) (xs.take (2 ^ L)) (xs.drop (2 ^ L))).length = 2 ^ L := by
      rw [List.length_zipWith, hlo, hhi, Nat.min_self]
    have hv : (zipIdxWith (fun i a b => shiftMod K (subMod (2 ^ K + 1) a b) (i * step)) 0
        (xs.take (2 ^ L)) (xs.drop (2 ^ L))).length = 2 ^ L := by
      rw [zipIdxWith_length, hlo, hhi, Nat.min_self]
    rw [ih _ _ hu, ih _ _ hv, Nat.pow_succ]; omega

theorem ntt_lt (K : Nat) (hK : 0 < K) :
    ∀ L step xs, xs.length = 2 ^ L → (∀ x ∈ xs, x < 2 ^ K + 1) →
      ∀ y ∈ ntt K L step xs, y < 2 ^ K + 1 := by
  intro L
  induction L with
  | zero => intro step xs _ hlt y hy; exact hlt y hy
  | succ L ih =>
    intro step xs hlen hlt y hy
    simp only [ntt, List.mem_append] at hy
    have hlo_len : (xs.take (2 ^ L)).length = 2 ^ L := by
      rw [List.length_take, hlen]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hhi_len : (xs.drop (2 ^ L)).length = 2 ^ L := by
      rw [List.length_drop, hlen]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hlo_lt : ∀ x ∈ xs.take (2 ^ L), x < 2 ^ K + 1 := fun x hx => hlt x (List.mem_of_mem_take hx)
    have hhi_lt : ∀ x ∈ xs.drop (2 ^ L), x < 2 ^ K + 1 := fun x hx => hlt x (List.mem_of_mem_drop hx)
    rcases hy with hy | hy
    · refine ih (2 * step) _ (by rw [List.length_zipWith, hlo_len, hhi_len, Nat.min_self]) ?_ y hy
      intro z hz
      rw [List.mem_iff_getElem] at hz
      rcases hz with ⟨i, hi, rfl⟩
      rw [List.getElem_zipWith]
      exact addMod_lt (hlo_lt _ (List.getElem_mem _)) (hhi_lt _ (List.getElem_mem _))
    · refine ih (2 * step) _ (by rw [zipIdxWith_length, hlo_len, hhi_len, Nat.min_self]) ?_ y hy
      intro z hz
      rw [List.mem_iff_getElem] at hz
      rcases hz with ⟨i, hi, rfl⟩
      rw [zipIdxWith_getElem]
      exact shiftMod_lt hK (subMod_lt (hlo_lt _ (List.getElem_mem _)) (hhi_lt _ (List.getElem_mem _)))

theorem intt_length (K : Nat) :
    ∀ L step xs, xs.length = 2 ^ L → (intt K L step xs).length = 2 ^ L := by
  intro L
  induction L with
  | zero => intro step xs h; simpa [intt] using h
  | succ L ih =>
    intro step xs h
    simp only [intt, List.length_append]
    have hlo : (xs.take (2 ^ L)).length = 2 ^ L := by
      rw [List.length_take, h]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hhi : (xs.drop (2 ^ L)).length = 2 ^ L := by
      rw [List.length_drop, h]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hu := ih (2 * step) _ hlo
    have hv := ih (2 * step) _ hhi
    rw [zipIdxWith_length, zipIdxWith_length, hu, hv, Nat.min_self, Nat.pow_succ]; omega

theorem intt_lt (K : Nat) (hK : 0 < K) :
    ∀ L step xs, xs.length = 2 ^ L → (∀ x ∈ xs, x < 2 ^ K + 1) →
      ∀ y ∈ intt K L step xs, y < 2 ^ K + 1 := by
  intro L
  induction L with
  | zero => intro step xs _ hlt y hy; exact hlt y hy
  | succ L ih =>
    intro step xs hlen hlt y hy
    simp only [intt, List.mem_append] at hy
    have hlo_len : (xs.take (2 ^ L)).length = 2 ^ L := by
      rw [List.length_take, hlen]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hhi_len : (xs.drop (2 ^ L)).length = 2 ^ L := by
      rw [List.length_drop, hlen]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hu_lt := ih (2 * step) _ hlo_len (fun x hx => hlt x (List.mem_of_mem_take hx))
    have hv_lt := ih (2 * step) _ hhi_len (fun x hx => hlt x (List.mem_of_mem_drop hx))
    rcases hy with hy | hy
    · rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨i, hi, rfl⟩
      rw [zipIdxWith_getElem]
      exact addMod_lt (hu_lt _ (List.getElem_mem _)) (shiftMod_lt hK (hv_lt _ (List.getElem_mem _)))
    · rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨i, hi, rfl⟩
      rw [zipIdxWith_getElem]
      exact subMod_lt (hu_lt _ (List.getElem_mem _)) (shiftMod_lt hK (hv_lt _ (List.getElem_mem _)))

theorem polyEval_append (X : Nat) :
    ∀ xs ys, polyEval X (xs ++ ys) = polyEval X xs + X ^ xs.length * polyEval X ys := by
  intro xs
  induction xs with
  | nil => intro ys; simp [polyEval]
  | cons a as ih =>
    intro ys
    simp only [List.cons_append, polyEval, List.length_cons, ih, Nat.mul_add]
    rw [Nat.pow_succ, Nat.mul_comm (X ^ as.length) X, Nat.mul_assoc]
    omega

theorem polyEval_replicate_zero (X : Nat) :
    ∀ n, polyEval X (List.replicate n 0) = 0 := by
  intro n
  induction n with
  | zero => simp [polyEval]
  | succ n ih => simp [List.replicate_succ, polyEval, ih]

theorem polyEval_padZeros (X n : Nat) (xs : List Nat) :
    polyEval X (padZeros n xs) = polyEval X xs := by
  simp [padZeros, polyEval_append, polyEval_replicate_zero]

theorem polyEval_zipWith_addMod (P X : Nat) :
    ∀ xs ys, xs.length = ys.length → (∀ x ∈ xs, x < P) → (∀ y ∈ ys, y < P) →
      polyEval X (List.zipWith (addMod P) xs ys) % P = (polyEval X xs + polyEval X ys) % P := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen _ _
    cases ys with
    | nil => simp [polyEval]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro ys hlen hxa hyb
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.zipWith_cons_cons, polyEval]
      have ha : a < P := hxa a (List.mem_cons_self ..)
      have hb : b < P := hyb b (List.mem_cons_self ..)
      have hih := ih bs (by simpa using hlen)
        (fun x hx => hxa x (List.mem_cons_of_mem a hx))
        (fun y hy => hyb y (List.mem_cons_of_mem b hy))
      rw [Nat.add_mod, addMod_mod ha hb, Nat.mul_mod X (polyEval X _), hih, ← Nat.mul_mod]
      rw [Nat.mul_add]
      have hre : a + b + (X * polyEval X as + X * polyEval X bs) =
          (a + X * polyEval X as) + (b + X * polyEval X bs) := by omega
      rw [← Nat.add_mod, hre]

theorem polyEval_zipIdxWith_subShift (K step m : Nat) (hK : 0 < K) :
    ∀ k xs ys, xs.length = ys.length →
      (∀ x ∈ xs, x < 2 ^ K + 1) → (∀ y ∈ ys, y < 2 ^ K + 1) →
      (polyEval (2 ^ (2 * step * m))
        (zipIdxWith (fun i a b => shiftMod K (subMod (2 ^ K + 1) a b) (i * step)) k xs ys) +
        2 ^ (k * step) * polyEval (2 ^ (step * (2 * m + 1))) ys) % (2 ^ K + 1) =
      (2 ^ (k * step) * polyEval (2 ^ (step * (2 * m + 1))) xs) % (2 ^ K + 1) := by
  intro k xs
  induction xs generalizing k with
  | nil =>
    intro ys hlen _ _
    cases ys with
    | nil => simp [zipIdxWith, polyEval]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro ys hlen hxa hyb
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      let P := 2 ^ K + 1
      have ha : a < P := hxa a (List.mem_cons_self ..)
      have hb : b < P := hyb b (List.mem_cons_self ..)
      have hih := ih (k + 1) bs (by simpa using hlen)
        (fun x hx => hxa x (List.mem_cons_of_mem a hx))
        (fun y hy => hyb y (List.mem_cons_of_mem b hy))
      simp only [zipIdxWith, polyEval]
      have hhead : (shiftMod K (subMod P a b) (k * step) + 2 ^ (k * step) * b) % P =
          (2 ^ (k * step) * a) % P := by
        rw [Nat.add_mod, shiftMod_mod hK (subMod_lt ha hb), ← Nat.add_mod]
        have h1 : subMod P a b * 2 ^ (k * step) + 2 ^ (k * step) * b =
            (subMod P a b + b) * 2 ^ (k * step) := by rw [Nat.add_mul, Nat.mul_comm b]
        rw [h1, Nat.mul_mod, subMod_add_mod ha hb, ← Nat.mul_mod, Nat.mul_comm]
      have hexp : 2 ^ (k * step) * 2 ^ (step * (2 * m + 1)) =
          2 ^ (2 * step * m) * 2 ^ ((k + 1) * step) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        have h1 : (k + 1) * step = k * step + step := Nat.succ_mul k step
        have h2 : step * (2 * m + 1) = 2 * step * m + step := by
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm step 2]
        omega
      let Z := polyEval (2 ^ (2 * step * m))
        (zipIdxWith (fun i a b => shiftMod K (subMod P a b) (i * step)) (k + 1) as bs)
      let Y := polyEval (2 ^ (step * (2 * m + 1))) bs
      let X := polyEval (2 ^ (step * (2 * m + 1))) as
      have htail : (2 ^ (2 * step * m) * Z + 2 ^ (k * step) * (2 ^ (step * (2 * m + 1)) * Y)) % P =
          (2 ^ (k * step) * (2 ^ (step * (2 * m + 1)) * X)) % P := by
        rw [← Nat.mul_assoc (2 ^ (k * step)), ← Nat.mul_assoc (2 ^ (k * step)), hexp,
            Nat.mul_assoc (2 ^ (2 * step * m)), Nat.mul_assoc (2 ^ (2 * step * m)),
            ← Nat.mul_add, Nat.mul_mod, hih, ← Nat.mul_mod]
      have hsum : (shiftMod K (subMod P a b) (k * step) + 2 ^ (2 * step * m) * Z +
          2 ^ (k * step) * (b + 2 ^ (step * (2 * m + 1)) * Y)) % P =
          ((shiftMod K (subMod P a b) (k * step) + 2 ^ (k * step) * b) +
           (2 ^ (2 * step * m) * Z + 2 ^ (k * step) * (2 ^ (step * (2 * m + 1)) * Y))) % P := by
        congr 1; rw [Nat.mul_add]; omega
      have hrhs : (2 ^ (k * step) * (a + 2 ^ (step * (2 * m + 1)) * X)) % P =
          (2 ^ (k * step) * a + 2 ^ (k * step) * (2 ^ (step * (2 * m + 1)) * X)) % P := by
        congr 1; rw [Nat.mul_add]
      change (shiftMod K (subMod P a b) (k * step) + 2 ^ (2 * step * m) * Z +
          2 ^ (k * step) * (b + 2 ^ (step * (2 * m + 1)) * Y)) % P =
          (2 ^ (k * step) * (a + 2 ^ (step * (2 * m + 1)) * X)) % P
      rw [hsum, hrhs, Nat.add_mod, hhead, htail, ← Nat.add_mod]

/-- Core NTT evaluation theorem: `ntt K L step xs` evaluates `polyEval (2^(step * bitRev L j)) xs` mod `2^K + 1`. -/
theorem ntt_spec (K : Nat) (hK : 0 < K) :
    ∀ L step xs (hlen : xs.length = 2 ^ L), (∀ x ∈ xs, x < 2 ^ K + 1) →
      (L = 0 ∨ (step * 2 ^ (L - 1)) % (2 * K) = K) →
      ∀ (j : Nat) (hj : j < 2 ^ L),
        ((ntt K L step xs)[j]'(by rw [ntt_length K L step xs hlen]; exact hj)) % (2 ^ K + 1) =
        polyEval (2 ^ (step * bitRev L j)) xs % (2 ^ K + 1) := by
  intro L
  induction L with
  | zero =>
    intro step xs hlen _ _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    cases xs with
    | nil => simp at hlen
    | cons a as =>
      cases as with
      | nil => simp [ntt, bitRev, polyEval]
      | cons _ _ => simp at hlen
  | succ L ih =>
    intro step xs hlen hlt hroot j hj
    have hroot' : (step * 2 ^ L) % (2 * K) = K := by
      rcases hroot with h0 | hr
      · omega
      · simpa using hr
    have hsub_root : L = 0 ∨ ((2 * step) * 2 ^ (L - 1)) % (2 * K) = K := by
      cases L with
      | zero => left; rfl
      | succ L' =>
        right
        have heq : 2 * step * 2 ^ L' = step * 2 ^ (L' + 1) := by
          rw [Nat.pow_succ]; ac_rfl
        simpa [heq] using hroot'
    let P := 2 ^ K + 1
    let lo := xs.take (2 ^ L)
    let hi := xs.drop (2 ^ L)
    have hlo_len : lo.length = 2 ^ L := by
      rw [List.length_take, hlen]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hhi_len : hi.length = 2 ^ L := by
      rw [List.length_drop, hlen]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hxs_eq : xs = lo ++ hi := (List.take_append_drop (2 ^ L) xs).symm
    have hlo_lt : ∀ x ∈ lo, x < P := fun x hx => hlt x (List.mem_of_mem_take hx)
    have hhi_lt : ∀ x ∈ hi, x < P := fun x hx => hlt x (List.mem_of_mem_drop hx)
    let u := List.zipWith (addMod P) lo hi
    let v := zipIdxWith (fun i a b => shiftMod K (subMod P a b) (i * step)) 0 lo hi
    have hu_len : u.length = 2 ^ L := by rw [List.length_zipWith, hlo_len, hhi_len, Nat.min_self]
    have hv_len : v.length = 2 ^ L := by rw [zipIdxWith_length, hlo_len, hhi_len, Nat.min_self]
    have hu_lt : ∀ x ∈ u, x < P := by
      intro z hz; rw [List.mem_iff_getElem] at hz; rcases hz with ⟨i, hi', rfl⟩
      rw [List.getElem_zipWith]; exact addMod_lt (hlo_lt _ (List.getElem_mem _)) (hhi_lt _ (List.getElem_mem _))
    have hv_lt : ∀ x ∈ v, x < P := by
      intro z hz; rw [List.mem_iff_getElem] at hz; rcases hz with ⟨i, hi', rfl⟩
      rw [zipIdxWith_getElem]; exact shiftMod_lt hK (subMod_lt (hlo_lt _ (List.getElem_mem _)) (hhi_lt _ (List.getElem_mem _)))
    have hntt_u_len : (ntt K L (2 * step) u).length = 2 ^ L := ntt_length K L (2 * step) u hu_len
    simp only [ntt, bitRev]
    by_cases hjl : j < 2 ^ L
    · simp only [if_pos hjl]
      rw [List.getElem_append_left (by rw [hntt_u_len]; exact hjl)]
      rw [ih (2 * step) u hu_len hu_lt hsub_root j hjl]
      rw [polyEval_zipWith_addMod P _ lo hi (by omega) hlo_lt hhi_lt]
      have hexp : 2 * step * bitRev L j = step * (2 * bitRev L j) := by
        rw [Nat.mul_comm 2 step, Nat.mul_assoc]
      rw [hexp]
      have hsplit : polyEval (2 ^ (step * (2 * bitRev L j))) xs =
          polyEval (2 ^ (step * (2 * bitRev L j))) lo +
          (2 ^ (step * (2 * bitRev L j))) ^ (2 ^ L) * polyEval (2 ^ (step * (2 * bitRev L j))) hi := by
        rw [hxs_eq, polyEval_append, hlo_len]
      rw [hsplit]
      have hpow1 : (2 ^ (step * (2 * bitRev L j))) ^ (2 ^ L) % P = 1 % P := by
        rw [← Nat.pow_mul, pow_two_mod_period K _ hK]
        have hmul0 : (step * (2 * bitRev L j) * 2 ^ L) % (2 * K) = 0 := by
          have hr : step * (2 * bitRev L j) * 2 ^ L = (step * 2 ^ L) * 2 * bitRev L j := by ac_rfl
          rw [hr, Nat.mul_mod, Nat.mul_mod (step * 2 ^ L), hroot']
          have h2k : (K * (2 % (2 * K))) % (2 * K) = 0 := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm, Nat.mod_self]
          rw [h2k, Nat.zero_mul, Nat.zero_mod]
        rw [hmul0, Nat.pow_zero]
      rw [Nat.add_mod (polyEval _ lo) ((2 ^ _) ^ (2 ^ L) * _), Nat.mul_mod ((2 ^ _) ^ (2 ^ L)), hpow1,
          ← Nat.mul_mod, Nat.one_mul, ← Nat.add_mod]
    · simp only [if_neg hjl]
      have hj2 : j - 2 ^ L < 2 ^ L := by
        have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
        omega
      rw [List.getElem_append_right (by rw [hntt_u_len]; omega)]
      have hidx_eq : (ntt K L (2 * step) v)[j - (ntt K L (2 * step) u).length]'(by
          rw [ntt_length K L _ _ hv_len, hntt_u_len]; exact hj2) =
          (ntt K L (2 * step) v)[j - 2 ^ L]'(by rw [ntt_length K L _ _ hv_len]; exact hj2) := by
        congr 1; rw [hntt_u_len]
      rw [hidx_eq]
      rw [ih (2 * step) v hv_len hv_lt hsub_root (j - 2 ^ L) hj2]
      let m := bitRev L (j - 2 ^ L)
      let X := 2 ^ (step * (2 * m + 1))
      have hv_eq := polyEval_zipIdxWith_subShift K step m hK 0 lo hi (by omega) hlo_lt hhi_lt
      simp only [Nat.zero_mul, Nat.pow_zero, Nat.one_mul] at hv_eq
      have hP_pos : 0 < 2 ^ K + 1 := Nat.succ_pos _
      apply mod_eq_of_add_mod_eq hP_pos (z := polyEval X hi)
      rw [hv_eq]
      have hsplit : polyEval X xs = polyEval X lo + X ^ (2 ^ L) * polyEval X hi := by
        rw [hxs_eq, polyEval_append, hlo_len]
      change polyEval X lo % P = (polyEval X xs + polyEval X hi) % P
      rw [hsplit]
      have hpow_neg : X ^ (2 ^ L) % P = 2 ^ K % P := by
        change (2 ^ (step * (2 * m + 1))) ^ (2 ^ L) % P = 2 ^ K % P
        rw [← Nat.pow_mul, pow_two_mod_period K _ hK]
        have hmulK : (step * (2 * m + 1) * 2 ^ L) % (2 * K) = K := by
          have hr : step * (2 * m + 1) * 2 ^ L = (step * 2 ^ L) * (2 * m + 1) := by ac_rfl
          rw [hr, Nat.mul_mod, hroot']
          have h2 : K * ((2 * m + 1) % (2 * K)) % (2 * K) = (K * (2 * m + 1)) % (2 * K) := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [h2]
          have h1 : K * (2 * m + 1) = 2 * K * m + K := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm K 2]
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hmulK]
      have hrhs_add : (polyEval X lo + X ^ (2 ^ L) * polyEval X hi + polyEval X hi) % P =
          polyEval X lo % P := by
        rw [Nat.add_assoc, Nat.add_mod (polyEval X lo), Nat.add_mod (X ^ (2 ^ L) * polyEval X hi),
            Nat.mul_mod (X ^ (2 ^ L)), hpow_neg, ← Nat.mul_mod]
        have hfac : 2 ^ K * polyEval X hi + polyEval X hi = P * polyEval X hi := by
          change 2 ^ K * polyEval X hi + polyEval X hi = (2 ^ K + 1) * polyEval X hi
          rw [Nat.add_mul, Nat.one_mul]
        rw [← Nat.add_mod (2 ^ K * polyEval X hi), hfac, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
      rw [hrhs_add]

theorem intt_step_lo {P u tw a b c : Nat} (hP : 0 < P) (hu : u < P) (htw : tw < P)
    (heq : u % P = (c * a + c * b) % P) (ht : (tw + c * b) % P = (c * a) % P) :
    addMod P u tw % P = (c * 2 * a) % P := by
  rw [addMod_mod hu htw]
  apply mod_eq_of_add_mod_eq hP (z := c * b)
  rw [Nat.add_assoc, Nat.add_mod u, heq, ht, ← Nat.add_mod]
  congr 1
  have h1 : c * 2 * a = c * a + c * a := by rw [Nat.mul_two, Nat.add_mul]
  omega

theorem intt_step_hi {P u tw a b c : Nat} (hP : 0 < P) (hu : u < P) (htw : tw < P)
    (heq : u % P = (c * a + c * b) % P) (ht : (tw + c * b) % P = (c * a) % P) :
    subMod P u tw % P = (c * 2 * b) % P := by
  apply mod_eq_of_add_mod_eq hP (z := tw + c * b)
  rw [← Nat.add_assoc, Nat.add_mod (subMod P u tw + tw), subMod_add_mod hu htw, heq, ← Nat.add_mod]
  have hrhs : (c * 2 * b + (tw + c * b)) % P = (c * 2 * b + c * a) % P := by
    rw [Nat.add_mod (c * 2 * b), ht, ← Nat.add_mod]
  rw [hrhs]
  congr 1
  have h1 : c * 2 * b = c * b + c * b := by rw [Nat.mul_two, Nat.add_mul]
  omega

/-- Exact inversion theorem: `intt (ntt xs)` recovers `2^L * xs` mod `2^K + 1`. -/
theorem intt_ntt (K : Nat) (hK : 0 < K) :
    ∀ L step xs (hlen : xs.length = 2 ^ L), (∀ x ∈ xs, x < 2 ^ K + 1) →
      ∀ (i : Nat) (hi : i < 2 ^ L),
        ((intt K L step (ntt K L step xs))[i]'(by
          rw [intt_length K L step _ (ntt_length K L step xs hlen)]; exact hi)) % (2 ^ K + 1) =
        (2 ^ L * xs[i]'(by omega)) % (2 ^ K + 1) := by
  intro L
  induction L with
  | zero =>
    intro step xs hlen _ i hi
    simp [intt, ntt]
  | succ L ih =>
    intro step xs hlen hlt i hi
    let P := 2 ^ K + 1
    let lo := xs.take (2 ^ L)
    let hiL := xs.drop (2 ^ L)
    have hlo_len : lo.length = 2 ^ L := by
      rw [List.length_take, hlen]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hhi_len : hiL.length = 2 ^ L := by
      rw [List.length_drop, hlen]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
      omega
    have hlo_lt : ∀ x ∈ lo, x < P := fun x hx => hlt x (List.mem_of_mem_take hx)
    have hhi_lt : ∀ x ∈ hiL, x < P := fun x hx => hlt x (List.mem_of_mem_drop hx)
    let u := List.zipWith (addMod P) lo hiL
    let v := zipIdxWith (fun idx a b => shiftMod K (subMod P a b) (idx * step)) 0 lo hiL
    have hu_len : u.length = 2 ^ L := by rw [List.length_zipWith, hlo_len, hhi_len, Nat.min_self]
    have hv_len : v.length = 2 ^ L := by rw [zipIdxWith_length, hlo_len, hhi_len, Nat.min_self]
    have hu_lt : ∀ x ∈ u, x < P := by
      intro z hz; rw [List.mem_iff_getElem] at hz; rcases hz with ⟨idx, hidx, rfl⟩
      rw [List.getElem_zipWith]; exact addMod_lt (hlo_lt _ (List.getElem_mem _)) (hhi_lt _ (List.getElem_mem _))
    have hv_lt : ∀ x ∈ v, x < P := by
      intro z hz; rw [List.mem_iff_getElem] at hz; rcases hz with ⟨idx, hidx, rfl⟩
      rw [zipIdxWith_getElem]; exact shiftMod_lt hK (subMod_lt (hlo_lt _ (List.getElem_mem _)) (hhi_lt _ (List.getElem_mem _)))
    have hntt_u_len : (ntt K L (2 * step) u).length = 2 ^ L := ntt_length K L (2 * step) u hu_len
    have htake : (ntt K L (2 * step) u ++ ntt K L (2 * step) v).take (2 ^ L) = ntt K L (2 * step) u := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (ntt K L (2 * step) u ++ ntt K L (2 * step) v).drop (2 ^ L) = ntt K L (2 * step) v := by
      rw [List.drop_append, hntt_u_len, Nat.sub_self, List.drop_zero,
          List.drop_of_length_le (Nat.le_of_eq hntt_u_len), List.nil_append]
    let u' := intt K L (2 * step) (ntt K L (2 * step) u)
    let v' := intt K L (2 * step) (ntt K L (2 * step) v)
    have hu'_len : u'.length = 2 ^ L := intt_length K L _ _ hntt_u_len
    have hv'_len : v'.length = 2 ^ L := intt_length K L _ _ (ntt_length K L _ _ hv_len)
    have hu'_lt : ∀ x ∈ u', x < P := intt_lt K hK L _ _ hntt_u_len (ntt_lt K hK L _ _ hu_len hu_lt)
    have hv'_lt : ∀ x ∈ v', x < P := intt_lt K hK L _ _ (ntt_length K L _ _ hv_len) (ntt_lt K hK L _ _ hv_len hv_lt)
    have hstep_unfold : intt K (L + 1) step (ntt K (L + 1) step xs) =
        zipIdxWith (fun idx a b => addMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v' ++
        zipIdxWith (fun idx a b => subMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v' := by
      simp only [ntt, intt]
      change zipIdxWith _ 0 (intt K L (2 * step) ((ntt K L (2 * step) u ++ ntt K L (2 * step) v).take (2 ^ L)))
                            (intt K L (2 * step) ((ntt K L (2 * step) u ++ ntt K L (2 * step) v).drop (2 ^ L))) ++
             zipIdxWith _ 0 (intt K L (2 * step) ((ntt K L (2 * step) u ++ ntt K L (2 * step) v).take (2 ^ L)))
                            (intt K L (2 * step) ((ntt K L (2 * step) u ++ ntt K L (2 * step) v).drop (2 ^ L))) = _
      rw [htake, hdrop]
    have hw_len : (zipIdxWith (fun idx a b => addMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v').length = 2 ^ L := by
      rw [zipIdxWith_length, hu'_len, hv'_len, Nat.min_self]
    have hz_len : (zipIdxWith (fun idx a b => subMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v').length = 2 ^ L := by
      rw [zipIdxWith_length, hu'_len, hv'_len, Nat.min_self]
    have hstep_cancel : ∀ (idx : Nat) (hidx : idx < 2 ^ L),
        let a := lo[idx]'(by omega)
        let b := hiL[idx]'(by omega)
        let tw := shiftMod K (v'[idx]'(by omega)) (2 * K - (idx * step) % (2 * K))
        (u'[idx]'(by omega)) % P = (2 ^ L * a + 2 ^ L * b) % P ∧
        (tw + 2 ^ L * b) % P = (2 ^ L * a) % P ∧
        u'[idx]'(by omega) < P ∧ tw < P := by
      intro idx hidx
      have hu_i := ih (2 * step) u hu_len hu_lt idx hidx
      have hv_i := ih (2 * step) v hv_len hv_lt idx hidx
      have ha_lt : lo[idx]'(by omega) < P := hlo_lt _ (List.getElem_mem _)
      have hb_lt : hiL[idx]'(by omega) < P := hhi_lt _ (List.getElem_mem _)
      have hu'_i_lt : u'[idx]'(by omega) < P := hu'_lt _ (List.getElem_mem _)
      have hv'_i_lt : v'[idx]'(by omega) < P := hv'_lt _ (List.getElem_mem _)
      have hu_eq : (u'[idx]'(by omega)) % P = (2 ^ L * lo[idx]'(by omega) + 2 ^ L * hiL[idx]'(by omega)) % P := by
        rw [hu_i]; simp only [u, List.getElem_zipWith]
        rw [Nat.mul_mod, addMod_mod ha_lt hb_lt, ← Nat.mul_mod, Nat.mul_add]
      have htw_lt : shiftMod K (v'[idx]'(by omega)) (2 * K - (idx * step) % (2 * K)) < P :=
        shiftMod_lt hK hv'_i_lt
      have htw_eq : (shiftMod K (v'[idx]'(by omega)) (2 * K - (idx * step) % (2 * K))) % P =
          (2 ^ L * subMod P (lo[idx]'(by omega)) (hiL[idx]'(by omega))) % P := by
        rw [shiftMod_mod hK hv'_i_lt, Nat.mul_mod (v'[idx]'(by omega)), hv_i]
        simp only [v, zipIdxWith_getElem, Nat.zero_add]
        have hstep1 : (2 ^ L * shiftMod K (subMod P (lo[idx]'(by omega)) (hiL[idx]'(by omega))) (idx * step)) % P =
            (2 ^ L * (subMod P (lo[idx]'(by omega)) (hiL[idx]'(by omega)) * 2 ^ (idx * step))) % P := by
          rw [Nat.mul_mod (2 ^ L), shiftMod_mod hK (subMod_lt ha_lt hb_lt), ← Nat.mul_mod]
        rw [hstep1, ← Nat.mul_mod]
        have hassoc : 2 ^ L * (subMod P (lo[idx]'(by omega)) (hiL[idx]'(by omega)) * 2 ^ (idx * step)) *
            2 ^ (2 * K - (idx * step) % (2 * K)) =
            (2 ^ L * subMod P (lo[idx]'(by omega)) (hiL[idx]'(by omega))) *
            2 ^ (idx * step + (2 * K - (idx * step) % (2 * K))) := by
          rw [Nat.pow_add]; ac_rfl
        rw [hassoc]
        have hsum_mod : (idx * step + (2 * K - (idx * step) % (2 * K))) % (2 * K) = 0 := by
          have hdm := Nat.div_add_mod (idx * step) (2 * K)
          have hltm : (idx * step) % (2 * K) < 2 * K := Nat.mod_lt _ (by omega)
          have heq : idx * step + (2 * K - (idx * step) % (2 * K)) = 2 * K * (idx * step / (2 * K) + 1) := by
            rw [Nat.mul_succ]; omega
          rw [heq, Nat.mul_mod_right]
        rw [Nat.mul_mod (2 ^ L * subMod P _ _), pow_two_mod_period K _ hK, hsum_mod,
            Nat.pow_zero, ← Nat.mul_mod, Nat.mul_one]
      have htw_add : (shiftMod K (v'[idx]'(by omega)) (2 * K - (idx * step) % (2 * K)) +
          2 ^ L * hiL[idx]'(by omega)) % P = (2 ^ L * lo[idx]'(by omega)) % P := by
        rw [Nat.add_mod, htw_eq, ← Nat.add_mod, ← Nat.mul_add, Nat.mul_mod,
            subMod_add_mod ha_lt hb_lt, ← Nat.mul_mod]
      exact ⟨hu_eq, htw_add, hu'_i_lt, htw_lt⟩
    by_cases hil : i < 2 ^ L
    · have hget : (intt K (L + 1) step (ntt K (L + 1) step xs))[i]'(by
          rw [intt_length K (L + 1) step _ (ntt_length K (L + 1) step xs hlen)]; exact hi) =
          (zipIdxWith (fun idx a b => addMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v' ++
           zipIdxWith (fun idx a b => subMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v')[i]'(by
             rw [List.length_append, hw_len, hz_len]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
             omega) := by
        simp only [hstep_unfold]
      rw [hget, List.getElem_append_left (by rw [hw_len]; exact hil)]
      rw [zipIdxWith_getElem]; simp only [Nat.zero_add]
      rcases hstep_cancel i hil with ⟨hu_eq, htw_add, hu_i_lt, htw_lt⟩
      have hlo_i : lo[i]'(by omega) = xs[i]'(by omega) := List.getElem_take
      have hP_pos : 0 < P := by dsimp [P]; exact Nat.succ_pos _
      rw [Nat.pow_succ, ← hlo_i]
      exact intt_step_lo hP_pos hu_i_lt htw_lt hu_eq htw_add
    · have hi2 : i - 2 ^ L < 2 ^ L := by
        have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
        omega
      have hget : (intt K (L + 1) step (ntt K (L + 1) step xs))[i]'(by
          rw [intt_length K (L + 1) step _ (ntt_length K (L + 1) step xs hlen)]; exact hi) =
          (zipIdxWith (fun idx a b => addMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v' ++
           zipIdxWith (fun idx a b => subMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v')[i]'(by
             rw [List.length_append, hw_len, hz_len]; have : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ]; omega
             omega) := by
        simp only [hstep_unfold]
      rw [hget, List.getElem_append_right (by rw [hw_len]; omega)]
      have hidx_eq : (zipIdxWith (fun idx a b => subMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v')[
          i - (zipIdxWith (fun idx a b => addMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v').length]'(by
            rw [hz_len, hw_len]; exact hi2) =
          (zipIdxWith (fun idx a b => subMod P a (shiftMod K b (2 * K - idx * step % (2 * K)))) 0 u' v')[i - 2 ^ L]'(by
            rw [hz_len]; exact hi2) := by
        congr 1; rw [hw_len]
      rw [hidx_eq, zipIdxWith_getElem]; simp only [Nat.zero_add]
      let idx := i - 2 ^ L
      rcases hstep_cancel idx hi2 with ⟨hu_eq, htw_add, hu_i_lt, htw_lt⟩
      have hhi_i : hiL[idx]'(by omega) = xs[i]'(by omega) := by
        simp only [hiL, List.getElem_drop]; congr 1; omega
      have hP_pos : 0 < P := by dsimp [P]; exact Nat.succ_pos _
      rw [Nat.pow_succ, ← hhi_i]
      exact intt_step_hi hP_pos hu_i_lt htw_lt hu_eq htw_add

theorem schoolMul_length_le : ∀ as bs, (schoolMul as bs).length ≤ as.length + bs.length := by
  have hadd : ∀ xs ys, (listAdd xs ys).length ≤ max xs.length ys.length := by
    intro xs; induction xs with
    | nil => intro ys; simp [listAdd]
    | cons x xs ih =>
      intro ys; cases ys with
      | nil => simp [listAdd]
      | cons y ys => simp only [listAdd, List.length_cons]; have := ih ys; omega
  have hsc : ∀ c ys, (listScale c ys).length = ys.length := by
    intro c ys; induction ys with
    | nil => rfl
    | cons y ys ih => simp [listScale, ih]
  intro as; induction as with
  | nil => intro bs; simp [schoolMul]
  | cons a as ih =>
    intro bs
    simp only [schoolMul, List.length_cons]
    have h1 := hadd (listScale a bs) (0 :: schoolMul as bs)
    rw [hsc, List.length_cons] at h1
    have h2 := ih bs
    omega

/-- Main Fermat-Ring NTT Convolution Theorem:
    `polyEval X (fermatMul K L step as bs) = polyEval X as * polyEval X bs`! -/
theorem polyEval_fermatMul (K L step X : Nat) (hK : 0 < K) (hL : 1 ≤ L)
    (hroot : (step * 2 ^ (L - 1)) % (2 * K) = K)
    (as bs : List Nat)
    (hlen : as.length + bs.length ≤ 2 ^ L)
    (ha : ∀ a ∈ as, a < 2 ^ K + 1)
    (hb : ∀ b ∈ bs, b < 2 ^ K + 1)
    (hc : ∀ c ∈ schoolMul as bs, c < 2 ^ K + 1) :
    polyEval X (fermatMul K L step as bs) = polyEval X as * polyEval X bs := by
  let P := 2 ^ K + 1
  let n := 2 ^ L
  let ap := padZeros n as
  let bp := padZeros n bs
  let cs := schoolMul as bs
  let cp := padZeros n cs
  have hap_len : ap.length = n := by simp [ap, padZeros]; omega
  have hbp_len : bp.length = n := by simp [bp, padZeros]; omega
  have hcs_len : cs.length ≤ n := Nat.le_trans (schoolMul_length_le as bs) hlen
  have hcp_len : cp.length = n := by simp [cp, padZeros]; omega
  have hP_pos : 0 < P := by dsimp [P]; exact Nat.succ_pos _
  have hap_lt : ∀ x ∈ ap, x < P := by
    intro x hx; simp only [ap, padZeros, List.mem_append, List.mem_replicate] at hx
    rcases hx with h | ⟨_, rfl⟩; exact ha x h; exact hP_pos
  have hbp_lt : ∀ x ∈ bp, x < P := by
    intro x hx; simp only [bp, padZeros, List.mem_append, List.mem_replicate] at hx
    rcases hx with h | ⟨_, rfl⟩; exact hb x h; exact hP_pos
  have hcp_lt : ∀ x ∈ cp, x < P := by
    intro x hx; simp only [cp, padZeros, List.mem_append, List.mem_replicate] at hx
    rcases hx with h | ⟨_, rfl⟩; exact hc x h; exact hP_pos
  have hchat_eq : List.zipWith (fun a b => (a * b) % P) (ntt K L step ap) (ntt K L step bp) =
      ntt K L step cp := by
    apply List.ext_getElem
    · rw [List.length_zipWith, ntt_length K L step ap hap_len,
          ntt_length K L step bp hbp_len, ntt_length K L step cp hcp_len, Nat.min_self]
    · intro j hj1 hj2
      have hjn : j < n := by rw [ntt_length K L step cp hcp_len] at hj2; exact hj2
      rw [List.getElem_zipWith]
      have hlt_l : ((ntt K L step ap)[j]'(by rw [ntt_length K L step ap hap_len]; exact hjn) *
          (ntt K L step bp)[j]'(by rw [ntt_length K L step bp hbp_len]; exact hjn)) % P < P :=
        Nat.mod_lt _ hP_pos
      have hlt_r : (ntt K L step cp)[j]'hj2 < P :=
        ntt_lt K hK L step cp hcp_len hcp_lt _ (List.getElem_mem _)
      rw [← Nat.mod_eq_of_lt hlt_l, ← Nat.mod_eq_of_lt hlt_r]
      rw [Nat.mod_mod, Nat.mul_mod,
          ntt_spec K hK L step ap hap_len hap_lt (Or.inr hroot) j hjn,
          ntt_spec K hK L step bp hbp_len hbp_lt (Or.inr hroot) j hjn,
          ntt_spec K hK L step cp hcp_len hcp_lt (Or.inr hroot) j hjn,
          ← Nat.mul_mod]
      simp only [ap, bp, cp, cs, polyEval_padZeros, polyEval_schoolMul]
  have hferm_eq : fermatMul K L step as bs = cp := by
    unfold fermatMul
    change (intt K L step (List.zipWith (fun a b => (a * b) % P) (ntt K L step ap) (ntt K L step bp))).map
      (fun c => shiftMod K c (2 * K - L % (2 * K))) = cp
    rw [hchat_eq]
    apply List.ext_getElem
    · rw [List.length_map, intt_length K L step _ (ntt_length K L step cp hcp_len), hcp_len]
    · intro i hi1 hi2
      have hin : i < n := by omega
      rw [List.getElem_map]
      have hraw_lt : (intt K L step (ntt K L step cp))[i]'(by
          rw [intt_length K L step _ (ntt_length K L step cp hcp_len)]; exact hin) < P :=
        intt_lt K hK L step _ (ntt_length K L step cp hcp_len)
          (ntt_lt K hK L step cp hcp_len hcp_lt) _ (List.getElem_mem _)
      have hsh_lt : shiftMod K ((intt K L step (ntt K L step cp))[i]'(by
          rw [intt_length K L step _ (ntt_length K L step cp hcp_len)]; exact hin))
          (2 * K - L % (2 * K)) < P := shiftMod_lt hK hraw_lt
      have hcp_i_lt : cp[i]'hi2 < P := hcp_lt _ (List.getElem_mem _)
      rw [← Nat.mod_eq_of_lt hsh_lt, ← Nat.mod_eq_of_lt hcp_i_lt]
      rw [shiftMod_mod hK hraw_lt, Nat.mul_mod,
          intt_ntt K hK L step cp hcp_len hcp_lt i hin, ← Nat.mul_mod]
      have hmul_eq : 2 ^ L * cp[i]'hi2 * 2 ^ (2 * K - L % (2 * K)) =
          cp[i]'hi2 * 2 ^ (L + (2 * K - L % (2 * K))) := by
        rw [Nat.pow_add]; ac_rfl
      rw [hmul_eq, Nat.mul_mod, pow_two_mod_period K _ hK]
      have hsum0 : (L + (2 * K - L % (2 * K))) % (2 * K) = 0 := by
        have hdm := Nat.div_add_mod L (2 * K)
        have hltm : L % (2 * K) < 2 * K := Nat.mod_lt _ (by omega)
        have heq : L + (2 * K - L % (2 * K)) = 2 * K * (L / (2 * K) + 1) := by
          rw [Nat.mul_succ]; omega
        rw [heq, Nat.mul_mod_right]
      rw [hsum0, Nat.pow_zero, ← Nat.mul_mod, Nat.mul_one]
  rw [hferm_eq]
  simp only [cp, cs, polyEval_padZeros, polyEval_schoolMul]

end Erdos36UpperBound

end
