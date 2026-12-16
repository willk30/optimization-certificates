import Walk

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Walk49
open C49aSunflower C49aSunflower.Gluing

abbrev State := Fin 4
/-- One bit for each ordered state triple, in lexicographic order. -/
def allowed (i j k : State) : Prop :=
  (0xffccffdecd25ce53 : ℕ).testBit ((i.val*4+j.val)*4+k.val) = true
def firstBit : Edges Unit State Unit :=
  fun _ i => if i=0 then {∅} else if i=1 then {{()}} else ∅
def lastBit : Fam State Unit :=
  fun i => if i=0 then {{()}} else if i=1 then {∅} else ∅

theorem diag (i : State) : allowed i i i := by
  fin_cases i <;> unfold allowed <;> decide +kernel

theorem first_ok : Layer (fun (_ _ _ : Unit) => True) allowed firstBit := by
  intro i j k _ a b c x hx y hy z hz h
  have cases' (d : State) (w : Finset Unit) (g : w ∈ firstBit () d) :
      (d=0 ∧ w=∅) ∨ (d=1 ∧ w={ () }) := by
    fin_cases d <;> simp_all [firstBit]
  rcases cases' a x hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases cases' b y hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases cases' c z hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [IsInterEq] at h <;> simp <;> unfold allowed <;> decide +kernel

theorem last_ok : Strong allowed lastBit := by
  intro i j k r x hx y hy z hz h
  have cases' (d : State) (w : Finset Unit) (g : w ∈ lastBit d) :
      (d=0 ∧ w={ () }) ∨ (d=1 ∧ w=∅) := by
    fin_cases d <;> simp [lastBit] at g ⊢ <;> exact g
  rcases cases' i x hx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases cases' j y hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases cases' k z hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [IsInterEq] at h <;> revert r <;> unfold allowed <;> decide +kernel

def M : State → State → ℕ :=
  ![![562, 324, 12, 10], ![507, 361, 0, 0], ![82, 35, 0, 0], ![140, 64, 41, 2]]
def finish : State → ℕ := ![1, 1, 0, 0]

theorem walk_bound {B : Type} [Fintype B] [DecidableEq B] (width : Fintype.card B = 15)
    (E : Edges State State B) (h : Layer allowed allowed E)
    (sizes : ∀ i j, (E i j).card = M i j) (n : ℕ) :
    count M finish n 0 + count M finish n 1 ≤ maxSunflowerFree (15*n+2) := by
  obtain ⟨T,t,te,G,ct,g,hc⟩ := walks diag h last_ok n
  have sf : IsStrongSF (prepend firstBit G ()) := by
    intro x hx y hy z hz he
    exact (prepend_strong first_ok g (i:=()) (j:=()) (k:=()) trivial x hx y hy z hz he).2.2
  have eq : Fintype.card (Unit ⊕ T) = 15*n+2 := by
    rw [Fintype.card_sum,ct,Fintype.card_unit,width,Nat.mul_comm]; omega
  have bound := card_le_maxSunflowerFree_of_equiv eq sf
  have last_card : (fun j => (lastBit j).card) = finish := by
    funext j; fin_cases j <;> simp [lastBit,finish]
  simp only [sizes,last_card] at hc
  rw [prepend_card first_ok g (i:=()) trivial] at bound
  simpa [Fin.sum_univ_succ,firstBit,hc] using bound
end Walk49
