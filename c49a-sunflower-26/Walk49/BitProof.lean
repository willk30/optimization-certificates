import Index
namespace Walk49.Fast
open C49aSunflower.CoreMasks

/-- Every compatible prefix survives. The bits of the third word are
appended from low to high, so the mask index is a remainder. -/
theorem prefix_mem {x y z : ℕ} (h : flowerMask x y z = true) (n : ℕ) :
    (third x y n).testBit (z % 2^n) = true := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.mod_one,third]; decide
  | succ k ih =>
    have ok := (flowerMask_eq_true_iff x y z).mp h k
    have identity : z % 2^(k+1) =
        if z.testBit k then z % 2^k + 2^k else z % 2^k := by
      rw [Nat.pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (z / 2^k) with e|e <;> simp [e]
    have shifted : ((third x y k) <<< 2^k).testBit (z % 2^k + 2^k) = true := by
      rw [Nat.testBit_shiftLeft]
      simp [ih]
    rw [third,identity]
    cases hx : x.testBit k <;> cases hy : y.testBit k <;> cases hz : z.testBit k <;>
      simp [hx,hy,hz,Nat.testBit_or,ih,shifted] at ok ⊢

theorem third_mem {x y z : ℕ} (h : flowerMask x y z = true) (hz : z < 1024) :
    (third x y 10).testBit z = true := by
  simpa only [Nat.mod_eq_of_lt (show z < 2^10 from hz)] using prefix_mem h 10

theorem in_union {α : Type} {l : List α} {a : α} {i : ℕ} (f : α → ℕ)
    (ha : a ∈ l) (hi : (f a).testBit i = true) : (unionOf f l).testBit i = true := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    rw [unionOf,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl | h
    · exact Or.inl hi
    · exact Or.inr (ih h)

theorem words_mem {z : ℕ} {w : List ℕ} (hz : z ∈ w) : (words w).testBit z = true :=
  in_union (fun n => 2^n) hz Nat.testBit_two_pow_self

theorem bound {w : Bucket (List ℕ)} (hw : regular w = true) {z : ℕ} (hz : z ∈ w.val) :
    z < 1024 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ hw : _ ∧ _).1 z hz)

/-- A diagonal hit forces the three words to agree. -/
theorem diagonal_word {w : Bucket (List ℕ)} (hw : regular w = true) : clean w.val = true := by
  have ht : isolated w.val = true := (Bool.and_eq_true _ _ ▸ hw : _ ∧ _).2
  simp only [clean,List.all_eq_true]
  intro x hx y hy z hz
  cases h : flowerMask x y z with
  | false => simp
  | true =>
    have t := List.all_eq_true.mp (List.all_eq_true.mp ht x hx) y hy
    have bit : (third x y 10 &&& words w.val).testBit z = true := by
      rw [Nat.testBit_and,third_mem h (bound hw hz),words_mem hz]; rfl
    rw [beq_iff_eq.mp t] at bit
    by_cases xy : x = y
    · simp [xy,Nat.testBit_two_pow] at bit
      simp [xy,bit]
    · simp [xy] at bit

theorem linked {u v w : Bucket (List ℕ)} (hw : regular w = true)
    (h : hit u.val v.val w.val = true) : links u.val v.val w.val = true := by
  simp only [hit,List.any_eq_true] at h
  obtain ⟨x,hx,y,hy,z,hz,hf⟩ := h
  have hp : (possible u.val v.val).testBit z = true :=
    in_union _ hx (in_union _ hy (third_mem hf (bound hw hz)))
  have hb : (possible u.val v.val &&& words w.val).testBit z = true := by
    rw [Nat.testBit_and,hp,words_mem hz]; rfl
  simp only [links,bne_iff_ne]
  intro he
  simp [he] at hb

end Walk49.Fast
