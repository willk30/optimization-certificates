namespace C91

/-- Reversed-prefix edit distance: lists store prefixes newest-bit-first so appending one bit
is `b :: u`. -/
def editDistRev (u v : List Bool) : Nat :=
  match u, v with
  | [], v => v.length
  | _ :: u', [] => u'.length + 1
  | a :: u', b :: v' =>
    min (editDistRev u' (b :: v') + 1)
        (min (editDistRev (a :: u') v' + 1)
             (editDistRev u' v' + if a == b then 0 else 1))
termination_by u.length + v.length

/-- Standard edit distance between bitstrings (via reversed prefixes). -/
def editDist (u v : List Bool) : Nat :=
  editDistRev u.reverse v.reverse

@[simp] theorem editDistRev_nil_left (v : List Bool) : editDistRev [] v = v.length := by
  simp [editDistRev]

@[simp] theorem editDistRev_nil_right : (u : List Bool) → editDistRev u [] = u.length
  | [] => by simp
  | a :: u' => by simp [editDistRev]

theorem editDistRev_cons_cons (a b : Bool) (u v : List Bool) :
    editDistRev (a :: u) (b :: v) =
      min (editDistRev u (b :: v) + 1)
          (min (editDistRev (a :: u) v + 1)
               (editDistRev u v + if a == b then 0 else 1)) := by
  rw [editDistRev]

theorem editDistRev_del_left (a : Bool) (u : List Bool) (v : List Bool) :
    editDistRev (a :: u) v ≤ editDistRev u v + 1 := by
  cases v with
  | nil => simp
  | cons b v' =>
    rw [editDistRev_cons_cons]
    exact Nat.min_le_left _ _

theorem editDistRev_del_right (u : List Bool) (b : Bool) (v : List Bool) :
    editDistRev u (b :: v) ≤ editDistRev u v + 1 := by
  cases u with
  | nil => simp
  | cons a u' =>
    rw [editDistRev_cons_cons]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

theorem editDistRev_sub (a b : Bool) (u v : List Bool) :
    editDistRev (a :: u) (b :: v) ≤ editDistRev u v + (if a == b then 0 else 1) := by
  rw [editDistRev_cons_cons]
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem editDistRev_swap (u v : List Bool) : editDistRev v u = editDistRev u v := by
  match u, v with
  | [], [] => rfl
  | [], b :: v' => simp
  | a :: u', [] => simp
  | a :: u', b :: v' =>
    rw [editDistRev_cons_cons, editDistRev_cons_cons]
    have h1 : editDistRev v' (a :: u') = editDistRev (a :: u') v' := editDistRev_swap (a :: u') v'
    have h2 : editDistRev (b :: v') u' = editDistRev u' (b :: v') := editDistRev_swap u' (b :: v')
    have h3 : editDistRev v' u' = editDistRev u' v' := editDistRev_swap u' v'
    have hc : (b == a) = (a == b) := by cases a <;> cases b <;> rfl
    rw [h1, h2, h3, hc]
    omega
termination_by u.length + v.length

theorem editDistRev_flip (u v : List Bool) :
    editDistRev (u.map (!·)) (v.map (!·)) = editDistRev u v := by
  match u, v with
  | [], v => simp
  | a :: u', [] => simp
  | a :: u', b :: v' =>
    simp only [List.map_cons]
    rw [editDistRev_cons_cons, editDistRev_cons_cons]
    have h1 := editDistRev_flip u' (b :: v')
    have h2 := editDistRev_flip (a :: u') v'
    have h3 := editDistRev_flip u' v'
    simp only [List.map_cons] at h1 h2
    have hb : ((!a) == (!b)) = (a == b) := by cases a <;> cases b <;> rfl
    rw [h1, h2, h3, hb]
termination_by u.length + v.length

def listMinNat : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: xs => min x (listMinNat (y :: xs))

theorem listMinNat_le_of_mem {x : Nat} : {l : List Nat} → x ∈ l → listMinNat l ≤ x
  | [], h => by cases h
  | [y], h => by
    simp only [List.mem_singleton] at h
    subst h; exact Nat.le_refl _
  | y :: z :: xs, h => by
    cases h with
    | head => exact Nat.min_le_left _ _
    | tail _ h' => exact Nat.le_trans (Nat.min_le_right _ _) (listMinNat_le_of_mem h')

/-- Minimum anti-diagonal edit distance `V_M(X, Y) = min_{0 ≤ i ≤ M} editDist (X.take i) (Y.take (M - i))`. -/
def minAntiDiagCost (M : Nat) (X Y : List Bool) : Nat :=
  listMinNat ((List.range (M + 1)).map fun i => editDist (X.take i) (Y.take (M - i)))

theorem minAntiDiagCost_le {M i : Nat} (hi : i ≤ M) (X Y : List Bool) :
    minAntiDiagCost M X Y ≤ editDist (X.take i) (Y.take (M - i)) := by
  apply listMinNat_le_of_mem
  apply List.mem_map.mpr
  refine ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩

end C91
