import BitProof
namespace Walk49.Fast
open C49aSunflower.CoreMasks

/-- Only coverage is needed. A spurious entry could make the check fail,
but it cannot hide a compatible triple. -/
theorem route {α : Type} [DecidableEq α] {l : List (Bucket α)} {p : α → α → α → Bool}
    (h : l.all (check l p) = true) {x y z : Bucket α} {a b i : ℕ}
    (hx : holds l x a = true) (hy : holds l y b = true) (hz : holds l z i = true)
    (hp : p x.val y.val z.val = true) : (chunk x y).testBit i = true := by
  simp only [holds,Bool.and_eq_true,decide_eq_true_eq] at hx hy hz
  have e := List.all_eq_true.mp (List.all_eq_true.mp h x hx.2) y hy.2
  rw [beq_iff_eq.mp e]
  unfold scan
  apply in_union _ hz.2
  simpa [hp] using hz.1

variable {d : Book} {rs : List Row} {c : Columns}

theorem get_row (h : Certificate d rs c) {i a : State} {v : Box} (hv : v ∈ d i a) :
    ∃ x ∈ rs, x.src.val = i ∧ x.dst.val = a ∧ x.box = v := by
  rw [← h.same i a,unpack,List.mem_filterMap] at hv
  obtain ⟨x,hx,e⟩ := hv
  split at e
  · rename_i eq
    exact ⟨x,hx,eq.1,eq.2,Option.some.inj e⟩
  · contradiction

theorem member_of_holds {α : Type} [DecidableEq α] {l : List (Bucket α)} {x : Bucket α}
    {i : ℕ} (hx : holds l x i = true) : x ∈ l := by
  simp only [holds,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact hx.2

/-- The intersection of the five masks contains only the diagonal.
This handles all ordered triples, including repeated rows. -/
theorem collapse (h : Certificate d rs c) {x y z : Row}
    (hx : x ∈ rs) (hy : y ∈ rs) (hz : z ∈ rs)
    (s : allowed x.src.val y.src.val z.src.val)
    (t : endRisk x.dst.val y.dst.val z.dst.val = true)
    (lo : flowerMask x.lo.val y.lo.val z.lo.val = true)
    (m : hit x.mid.val y.mid.val z.mid.val = true)
    (u : hit x.hi.val y.hi.val z.hi.val = true) : x = y ∧ x = z := by
  have ax := List.all_eq_true.mp h.member x hx
  have ay := List.all_eq_true.mp h.member y hy
  have az := List.all_eq_true.mp h.member z hz
  simp only [covered,Bool.and_eq_true] at ax ay az
  obtain ⟨⟨⟨⟨xs,xd⟩,xl⟩,xm⟩,xu⟩ := ax
  obtain ⟨⟨⟨⟨ys,yd⟩,yl⟩,ym⟩,yu⟩ := ay
  obtain ⟨⟨⟨⟨zs,zd⟩,zl⟩,zm⟩,zu⟩ := az
  have ms := route h.source xs ys zs (decide_eq_true s)
  have md := route h.target xd yd zd t
  have ml := route h.low xl yl zl lo
  have mm := route h.middle xm ym zm (linked (List.all_eq_true.mp h.rm _ (member_of_holds zm)) m)
  have mu := route h.high xu yu zu (linked (List.all_eq_true.mp h.rh _ (member_of_holds zu)) u)
  have p := List.all_eq_true.mp (List.all_eq_true.mp h.pairs x hx) y hy
  unfold test at p
  have eq := congrArg (fun n : ℕ => n.testBit z.idx) (beq_iff_eq.mp p)
  simp only [Nat.testBit_and,ms,md,ml,mm,mu,Bool.and_self] at eq
  by_cases e : x.idx = y.idx
  · rw [ite_eq_left (beq_iff_eq.mpr e),Nat.testBit_two_pow] at eq
    exact ⟨List.inj_on_of_nodup_map h.ids hx hy e,
      List.inj_on_of_nodup_map h.ids hx hz (of_decide_eq_true eq.symm)⟩
  · simp [e] at eq

theorem sound (h : Certificate d rs c) : safe d := by
  intro i j k s a b f
  by_cases ok : allowed a b f ∧ ¬(a=b ∧ b=f)
  · exact Or.inl ok
  have risk : endRisk a b f = true := by
    simp only [endRisk,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    tauto
  right
  intro X hX Y hY Z hZ
  obtain ⟨x,hx,rfl,rfl,rfl⟩ := get_row h hX
  obtain ⟨y,hy,rfl,rfl,rfl⟩ := get_row h hY
  obtain ⟨z,hz,rfl,rfl,rfl⟩ := get_row h hZ
  unfold gate
  split
  · rename_i hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨rfl,rfl⟩ := collapse h hx hy hz s risk hf.1.1 hf.1.2 hf.2
    have hc := List.all_eq_true.mp h.member x hx
    simp only [covered,Bool.and_eq_true] at hc
    have hm := diagonal_word (List.all_eq_true.mp h.rm _ (member_of_holds hc.1.2))
    have hu := diagonal_word (List.all_eq_true.mp h.rh _ (member_of_holds hc.2))
    simp [diag,Row.box,hm,hu]
  · rfl

#print axioms sound
end Walk49.Fast
