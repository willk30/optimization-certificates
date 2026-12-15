import Routing

namespace Walk49.Data
open Fast

/-- Redirect the 3 to 3 loop to state 1 without changing any of its words. -/
def redirect : Book := fun i j =>
  if i = 3 ∧ j = 1 then book 3 3 else
  if i = 3 ∧ j = 3 then [] else book i j

theorem bad_size : ¬ shape redirect := by
  intro h
  have wrong : ((redirect 3 1).map fun r => r.mid.length * r.hi.length).sum ≠ M 3 1 := by
    decide +kernel
  exact wrong (h 3 1).2.2

/-- The two loops have a common box. The redirected edge produces an illegal
constant destination at (1 to 1, 3 to 1, 3 to 1), regardless of the counts. -/
theorem bad_return : ¬ safe redirect := by
  intro h
  have r : allowed 1 3 3 := by unfold allowed; decide +kernel
  rcases h 1 3 3 r 1 1 1 with ok | ht
  · exact ok.2 ⟨rfl,rfl⟩
  · let x : Box := ⟨7,w0,w1⟩
    have hx : x ∈ redirect 1 1 := by decide +kernel
    have hy : x ∈ redirect 3 1 := by decide +kernel
    have fail : gate 1 3 3 1 1 1 x x x = false := by decide +kernel
    exact Bool.noConfusion (fail.symm.trans (ht x hx x hy x hy))

/-- Dropping an allowed third source from the packed cache fails the scan. -/
theorem bad_cache : check srcFields beginOK {src0 with answers := 0} = false := by
  decide +kernel

#print axioms bad_size
#print axioms bad_return
#print axioms bad_cache
end Walk49.Data
