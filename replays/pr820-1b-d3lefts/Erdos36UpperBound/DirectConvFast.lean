module

public import Erdos36UpperBound.DirectConv

@[expose] public section

/-!
# Fast Shift-Based Local Slice Checker (Zero `2 ^ 8257536` Allocation)

Provides `sliceBlockFast s As Bs t`, which computes `sliceBlock (2 ^ s) As Bs t` using pure
bit-shifts (`>>> s` and `<<< s`) and `convCoeffFast`, avoiding ever materializing `2 ^ 8257536`
and allowing each output block `t` to be verified in its own independent `theorem` (so Lean
frees `m_whnf_core_cache` after every single block, keeping peak RAM `< 4 GB`).
-/

namespace Erdos36UpperBound.Direct

/-- Shift-based local carry-free output block `S_t = (C_{t-1} >>> s) + (C_t mod 2^s)`. -/
def sliceBlockFast (s : Nat) (As Bs : List Nat) (t : Nat) : Nat :=
  let prev := if t == 0 then 0 else convCoeffFast As Bs (t - 1) >>> s
  let ct := convCoeffFast As Bs t
  let rem := ct - ((ct >>> s) <<< s)
  prev + rem

theorem sliceBlockFast_eq (s : Nat) (As Bs : List Nat) (t : Nat) :
    sliceBlockFast s As Bs t = sliceBlock (2 ^ s) As Bs t := by
  unfold sliceBlockFast sliceBlock
  have hprev : (if t == 0 then 0 else convCoeffFast As Bs (t - 1) >>> s) =
      (if t == 0 then 0 else convCoeff As Bs (t - 1) / 2 ^ s) := by
    by_cases ht : (t == 0) = true
    · simp [ht]
    · simp only [ht, convCoeffFast_eq, Nat.shiftRight_eq_div_pow]
  have hrem : convCoeffFast As Bs t - ((convCoeffFast As Bs t >>> s) <<< s) =
      convCoeff As Bs t % 2 ^ s := by
    rw [convCoeffFast_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hdiv := Nat.div_add_mod (convCoeff As Bs t) (2 ^ s)
    have hmul : convCoeff As Bs t / 2 ^ s * 2 ^ s = 2 ^ s * (convCoeff As Bs t / 2 ^ s) :=
      Nat.mul_comm _ _
    omega
  dsimp only
  rw [hprev, hrem]

theorem checkSliceFast_sound (s b T_max d : Nat) (As Bs : List Nat) (t : Nat)
    (hs : s = b * 2 ^ d)
    (h : checkTree (sliceBlockFast s As Bs t) b T_max d = true) :
    checkTree (sliceBlock (2 ^ (b * 2 ^ d)) As Bs t) b T_max d = true := by
  rw [← hs, ← sliceBlockFast_eq s As Bs t]
  exact h

end Erdos36UpperBound.Direct

end
