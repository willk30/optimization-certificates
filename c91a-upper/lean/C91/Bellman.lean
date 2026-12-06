import C91.Symmetry

namespace C91

private theorem int_natCast_two_pow : ∀ M : Nat, ((2 ^ M : Nat) : Int) = (2 ^ M : Int)
  | 0 => rfl
  | M + 1 => by
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, int_natCast_two_pow M]
    rfl

private theorem int_two_pow_succ (M : Nat) : (2 ^ (M + 1) : Int) = 2 * (2 ^ M : Int) := by
  rw [Int.pow_succ, Int.mul_comm]

private theorem int_two_pow_nonneg (M : Nat) : (0 : Int) ≤ (2 ^ M : Int) := by
  rw [← int_natCast_two_pow M]; exact Int.natCast_nonneg _

private theorem int_two_pow_add (a b : Nat) : (2 ^ a : Int) * (2 ^ b : Int) = (2 ^ (a + b) : Int) := by
  rw [← int_natCast_two_pow a, ← int_natCast_two_pow b, ← int_natCast_two_pow (a + b),
      ← Int.natCast_mul, Nat.pow_add]

/-- All `2^M` binary strings of length `M`. -/
def allStrings : Nat → List (List Bool)
  | 0 => [[]]
  | M + 1 => (allStrings M).map (false :: ·) ++ (allStrings M).map (true :: ·)

private theorem allStrings_succ (M : Nat) :
    allStrings (M + 1) = (allStrings M).map (false :: ·) ++ (allStrings M).map (true :: ·) := rfl

theorem allStrings_length (M : Nat) : (allStrings M).length = 2 ^ M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [allStrings, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allStrings_length {M : Nat} {s : List Bool} (hs : s ∈ allStrings M) : s.length = M := by
  induction M generalizing s with
  | zero =>
    simp only [allStrings, List.mem_singleton] at hs
    subst hs; rfl
  | succ M ih =>
    simp only [allStrings, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · simp [ih ht]
    · simp [ih ht]

def sumInt (l : List Int) : Int :=
  l.foldr (· + ·) 0

@[simp] theorem sumInt_nil : sumInt [] = 0 := rfl
@[simp] theorem sumInt_cons (a : Int) (l : List Int) : sumInt (a :: l) = a + sumInt l := rfl

theorem sumInt_append (l1 l2 : List Int) : sumInt (l1 ++ l2) = sumInt l1 + sumInt l2 := by
  induction l1 with
  | nil => simp [sumInt]
  | cons a t ih => simp only [List.cons_append, sumInt_cons, ih, Int.add_assoc]

theorem sumInt_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map fun x => f x + g x) = sumInt (l.map f) + sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [List.map_cons, sumInt_cons, ih]
    omega

theorem sumInt_map_const {α : Type} (l : List α) (c : Int) :
    sumInt (l.map fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    have hlen : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    simp only [List.map_cons, sumInt_cons, ih, List.length_cons]
    rw [hlen, Int.add_mul, Int.one_mul]
    omega

theorem sumInt_map_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt (l.map fun x => c * f x) = c * sumInt (l.map f) := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [List.map_cons, sumInt_cons, ih, Int.mul_add]

theorem sumInt_map_le {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    sumInt (l.map f) ≤ sumInt (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, sumInt_cons]
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem sumInt_map_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumInt ((l.map g).map f) = sumInt (l.map fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumInt_cons, ih]

theorem sumInt_take_M (M : Nat) (f : List Bool → Int) :
    sumInt ((allStrings (M + 1)).map fun s => f (s.take M)) =
      2 * sumInt ((allStrings M).map f) := by
  induction M generalizing f with
  | zero =>
    simp [allStrings, sumInt]
    omega
  | succ M ih =>
    have hL : sumInt ((allStrings (M + 2)).map fun s => f (s.take (M + 1))) =
        sumInt ((allStrings (M + 1)).map fun s => f (false :: s.take M)) +
        sumInt ((allStrings (M + 1)).map fun s => f (true :: s.take M)) := by
      rw [allStrings_succ (M + 1), List.map_append, sumInt_append, sumInt_map_map, sumInt_map_map]
      simp only [List.take_succ_cons]
    have hR : sumInt ((allStrings (M + 1)).map f) =
        sumInt ((allStrings M).map fun u => f (false :: u)) +
        sumInt ((allStrings M).map fun u => f (true :: u)) := by
      rw [allStrings_succ M, List.map_append, sumInt_append, sumInt_map_map, sumInt_map_map]
    rw [hL, hR, ih (fun u => f (false :: u)), ih (fun u => f (true :: u))]
    omega

def runPairsCost {w : Nat} (pol : RawState w → Bool) :
    Nat → RawState w → List Bool → List Bool → Int
  | 0, _, _, _ => 0
  | M + 1, s, X, Y =>
    if pol s then
      match Y with
      | [] => 0
      | y :: ys =>
        let r := stepDir true s y
        r.1 + runPairsCost pol M r.2 X ys
    else
      match X with
      | [] => 0
      | x :: xs =>
        let r := stepDir false s x
        r.1 + runPairsCost pol M r.2 xs Y

theorem runPairsCost_take_right {w : Nat} (pol : RawState w → Bool) :
    ∀ (M : Nat) (s : RawState w) (X Y : List Bool),
      runPairsCost pol M s X (Y.take M) = runPairsCost pol M s X Y
  | 0, _, _, _ => rfl
  | M + 1, s, X, Y => by
    simp only [runPairsCost]
    cases hpol : pol s with
    | false =>
      cases X with
      | nil => simp
      | cons x xs =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := runPairsCost_take_right pol M (stepDir false s x).2 xs Y
        have h2 := runPairsCost_take_right pol M (stepDir false s x).2 xs (Y.take (M + 1))
        have hY : (Y.take (M + 1)).take M = Y.take M := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ M)]
        rw [← h2, hY, h1]
    | true =>
      cases Y with
      | nil => simp
      | cons y ys =>
        simp only [↓reduceIte, List.take_succ_cons]
        rw [runPairsCost_take_right pol M (stepDir true s y).2 X ys]

theorem runPairsCost_take_left {w : Nat} (pol : RawState w → Bool) :
    ∀ (M : Nat) (s : RawState w) (X Y : List Bool),
      runPairsCost pol M s (X.take M) Y = runPairsCost pol M s X Y
  | 0, _, _, _ => rfl
  | M + 1, s, X, Y => by
    simp only [runPairsCost]
    cases hpol : pol s with
    | false =>
      cases X with
      | nil => simp
      | cons x xs =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
        rw [runPairsCost_take_left pol M (stepDir false s x).2 xs Y]
    | true =>
      cases Y with
      | nil => simp
      | cons y ys =>
        simp only [↓reduceIte]
        have h1 := runPairsCost_take_left pol M (stepDir true s y).2 X ys
        have h2 := runPairsCost_take_left pol M (stepDir true s y).2 (X.take (M + 1)) ys
        have hX : (X.take (M + 1)).take M = X.take M := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ M)]
        rw [← h2, hX, h1]

theorem runPairsCost_ge_minAntiDiag {w : Nat} (pol : RawState w → Bool) :
    ∀ (M : Nat) (s : RawState w) (X_rev Y_rev X Y : List Bool) (B : Int),
      ValidState w X_rev Y_rev B s →
      M ≤ X.length → M ≤ Y.length →
      (minAntiDiagCost (X_rev.length + Y_rev.length + M) (X_rev.reverse ++ X) (Y_rev.reverse ++ Y) : Int) ≤
        B + runPairsCost pol M s X Y
  | 0, s, X_rev, Y_rev, X, Y, B, hs, _, _ => by
    simp only [runPairsCost, Nat.add_zero, Int.add_zero]
    have hcorner := valid_corner_le hs
    have hi : X_rev.length ≤ X_rev.length + Y_rev.length := Nat.le_add_right _ _
    have hmin := minAntiDiagCost_le hi (X_rev.reverse ++ X) (Y_rev.reverse ++ Y)
    have ht1 : (X_rev.reverse ++ X).take X_rev.length = X_rev.reverse := by
      have : X_rev.reverse.length = X_rev.length := List.length_reverse
      rw [← this, List.take_left]
    have ht2 : (Y_rev.reverse ++ Y).take (X_rev.length + Y_rev.length - X_rev.length) = Y_rev.reverse := by
      have hk : X_rev.length + Y_rev.length - X_rev.length = Y_rev.length := Nat.add_sub_cancel_left _ _
      rw [hk]
      have : Y_rev.reverse.length = Y_rev.length := List.length_reverse
      rw [← this, List.take_left]
    have hed : editDist ((X_rev.reverse ++ X).take X_rev.length)
        ((Y_rev.reverse ++ Y).take (X_rev.length + Y_rev.length - X_rev.length)) =
        editDistRev X_rev Y_rev := by
      rw [ht1, ht2, editDist, List.reverse_reverse, List.reverse_reverse]
    rw [hed] at hmin
    omega
  | M + 1, s, X_rev, Y_rev, X, Y, B, hs, hX, hY => by
    simp only [runPairsCost]
    cases hpol : pol s with
    | false =>
      cases X with
      | nil => simp at hX
      | cons x xs =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep := valid_stepDir false s X_rev Y_rev B x hs
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hX
        have ih := runPairsCost_ge_minAntiDiag pol M (stepDir false s x).2 (x :: X_rev) Y_rev xs Y
          (B + (stepDir false s x).1) hstep hX (Nat.le_trans (Nat.le_succ M) hY)
        have hlen : (x :: X_rev).length + Y_rev.length + M = X_rev.length + Y_rev.length + (M + 1) := by
          simp; omega
        have happ : (x :: X_rev).reverse ++ xs = X_rev.reverse ++ (x :: xs) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hlen, happ] at ih
        omega
    | true =>
      cases Y with
      | nil => simp at hY
      | cons y ys =>
        simp only [↓reduceIte]
        have hstep := valid_stepDir true s X_rev Y_rev B y hs
        simp only [↓reduceIte] at hstep
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hY
        have ih := runPairsCost_ge_minAntiDiag pol M (stepDir true s y).2 X_rev (y :: Y_rev) X ys
          (B + (stepDir true s y).1) hstep (Nat.le_trans (Nat.le_succ M) hX) hY
        have hlen : X_rev.length + (y :: Y_rev).length + M = X_rev.length + Y_rev.length + (M + 1) := by
          simp; omega
        have happ : (y :: Y_rev).reverse ++ ys = Y_rev.reverse ++ (y :: ys) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hlen, happ] at ih
        omega

def runTranscript {w : Nat} (pol : RawState w → Bool) (s : RawState w) : List Bool → Int
  | [] => 0
  | b :: bs =>
    let r := stepDir (pol s) s b
    r.1 + runTranscript pol r.2 bs

def sumPairsCost {w : Nat} (pol : RawState w → Bool) (M : Nat) (s : RawState w) : Int :=
  sumInt ((allStrings M).map fun X => sumInt ((allStrings M).map fun Y => runPairsCost pol M s X Y))

def sumTranscriptCost {w : Nat} (pol : RawState w → Bool) (M : Nat) (s : RawState w) : Int :=
  sumInt ((allStrings M).map fun ξ => runTranscript pol s ξ)

def sumMinAntiDiag (M : Nat) : Int :=
  sumInt ((allStrings M).map fun X => sumInt ((allStrings M).map fun Y => (minAntiDiagCost M X Y : Int)))

theorem sumPairs_eq_pow_sumTranscript {w : Nat} (pol : RawState w → Bool) :
    ∀ (M : Nat) (s : RawState w),
      sumPairsCost pol M s = (2 ^ M : Int) * sumTranscriptCost pol M s
  | 0, s => by
    simp [sumPairsCost, sumTranscriptCost, allStrings, runPairsCost, runTranscript, sumInt]
  | M + 1, s => by
    have htr (b : Bool) :
        sumInt ((allStrings M).map fun ξ => runTranscript pol s (b :: ξ)) =
        (2 ^ M : Int) * (stepDir (pol s) s b).1 +
          sumTranscriptCost pol M (stepDir (pol s) s b).2 := by
      have hfn : (fun ξ => runTranscript pol s (b :: ξ)) =
          (fun ξ => (stepDir (pol s) s b).1 + runTranscript pol (stepDir (pol s) s b).2 ξ) := by
        funext ξ; rfl
      rw [hfn, sumInt_map_add, sumInt_map_const, allStrings_length, int_natCast_two_pow]
      rfl
    have htr_tot : sumTranscriptCost pol (M + 1) s =
        (2 ^ M : Int) * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1) +
        (sumTranscriptCost pol M (stepDir (pol s) s false).2 +
         sumTranscriptCost pol M (stepDir (pol s) s true).2) := by
      show sumInt ((allStrings (M + 1)).map fun ξ => runTranscript pol s ξ) = _
      rw [allStrings_succ M, List.map_append, sumInt_append, sumInt_map_map, sumInt_map_map]
      rw [htr false, htr true, Int.mul_add]
      omega
    have hpow2 : (2 ^ (M + 1) : Int) = 2 * (2 ^ M : Int) := int_two_pow_succ M
    cases hpol : pol s with
    | false =>
      have hsub (b : Bool) :
          sumInt ((allStrings M).map fun xs =>
            sumInt ((allStrings (M + 1)).map fun Y => runPairsCost pol (M + 1) s (b :: xs) Y)) =
          (2 ^ (M + 1) : Int) * ((2 ^ M : Int) * (stepDir false s b).1) +
            2 * sumPairsCost pol M (stepDir false s b).2 := by
        have hstep (xs : List Bool) :
            sumInt ((allStrings (M + 1)).map fun Y => runPairsCost pol (M + 1) s (b :: xs) Y) =
            (2 ^ (M + 1) : Int) * (stepDir false s b).1 +
              2 * sumInt ((allStrings M).map fun Y' => runPairsCost pol M (stepDir false s b).2 xs Y') := by
          have hfn : (fun Y => runPairsCost pol (M + 1) s (b :: xs) Y) =
              (fun Y => (stepDir false s b).1 + runPairsCost pol M (stepDir false s b).2 xs (Y.take M)) := by
            funext Y
            simp only [runPairsCost, hpol, Bool.false_eq_true, ↓reduceIte]
            rw [runPairsCost_take_right]
          rw [hfn, sumInt_map_add, sumInt_map_const, allStrings_length, int_natCast_two_pow, sumInt_take_M]
        have hmap : ((allStrings M).map fun xs =>
            sumInt ((allStrings (M + 1)).map fun Y => runPairsCost pol (M + 1) s (b :: xs) Y)) =
            ((allStrings M).map fun xs =>
              (2 ^ (M + 1) : Int) * (stepDir false s b).1 +
                2 * sumInt ((allStrings M).map fun Y' => runPairsCost pol M (stepDir false s b).2 xs Y')) := by
          congr 1; funext xs; exact hstep xs
        rw [hmap, sumInt_map_add, sumInt_map_const, sumInt_map_mul_left, allStrings_length, int_natCast_two_pow]
        change (2 ^ M : Int) * ((2 ^ (M + 1) : Int) * (stepDir false s b).1) +
            2 * sumPairsCost pol M (stepDir false s b).2 = _
        rw [← Int.mul_assoc, Int.mul_comm (2 ^ M : Int) (2 ^ (M + 1) : Int), Int.mul_assoc]
      change sumInt (((allStrings M).map (false :: ·) ++ (allStrings M).map (true :: ·)).map fun X =>
          sumInt ((allStrings (M + 1)).map fun Y => runPairsCost pol (M + 1) s X Y)) = _
      rw [List.map_append, sumInt_append, sumInt_map_map, sumInt_map_map]
      rw [hsub false, hsub true]
      rw [sumPairs_eq_pow_sumTranscript pol M (stepDir false s false).2,
          sumPairs_eq_pow_sumTranscript pol M (stepDir false s true).2]
      rw [htr_tot, hpol]
      rw [Int.mul_add (2 ^ (M + 1) : Int), Int.mul_add (2 ^ (M + 1) : Int)]
      have ha (z : Int) : 2 * ((2 ^ M : Int) * z) = (2 ^ (M + 1) : Int) * z := by
        rw [← Int.mul_assoc, ← hpow2]
      have hc0 : (2 ^ (M + 1) : Int) * ((2 ^ M : Int) * ((stepDir false s false).1 + (stepDir false s true).1)) =
          (2 ^ (M + 1) : Int) * ((2 ^ M : Int) * (stepDir false s false).1) +
          (2 ^ (M + 1) : Int) * ((2 ^ M : Int) * (stepDir false s true).1) := by
        rw [Int.mul_add, Int.mul_add]
      rw [ha, ha, hc0]
      omega
    | true =>
      have hinner (X : List Bool) :
          sumInt ((allStrings (M + 1)).map fun Y => runPairsCost pol (M + 1) s X Y) =
          (2 ^ M : Int) * ((stepDir true s false).1 + (stepDir true s true).1) +
            (sumInt ((allStrings M).map fun ys => runPairsCost pol M (stepDir true s false).2 (X.take M) ys) +
             sumInt ((allStrings M).map fun ys => runPairsCost pol M (stepDir true s true).2 (X.take M) ys)) := by
        rw [allStrings_succ M, List.map_append, sumInt_append, sumInt_map_map, sumInt_map_map]
        have hstepb (b : Bool) :
            sumInt ((allStrings M).map fun ys => runPairsCost pol (M + 1) s X (b :: ys)) =
            (2 ^ M : Int) * (stepDir true s b).1 +
              sumInt ((allStrings M).map fun ys => runPairsCost pol M (stepDir true s b).2 (X.take M) ys) := by
          have hfn : (fun ys => runPairsCost pol (M + 1) s X (b :: ys)) =
              (fun ys => (stepDir true s b).1 + runPairsCost pol M (stepDir true s b).2 (X.take M) ys) := by
            funext ys
            simp only [runPairsCost, hpol, ↓reduceIte]
            rw [runPairsCost_take_left]
          rw [hfn, sumInt_map_add, sumInt_map_const, allStrings_length, int_natCast_two_pow]
        rw [hstepb false, hstepb true, Int.mul_add]
        omega
      have hmap : ((allStrings (M + 1)).map fun X =>
          sumInt ((allStrings (M + 1)).map fun Y => runPairsCost pol (M + 1) s X Y)) =
          ((allStrings (M + 1)).map fun X =>
            (2 ^ M : Int) * ((stepDir true s false).1 + (stepDir true s true).1) +
              (sumInt ((allStrings M).map fun ys => runPairsCost pol M (stepDir true s false).2 (X.take M) ys) +
               sumInt ((allStrings M).map fun ys => runPairsCost pol M (stepDir true s true).2 (X.take M) ys))) := by
        congr 1; funext X; exact hinner X
      change sumInt ((allStrings (M + 1)).map fun X =>
          sumInt ((allStrings (M + 1)).map fun Y => runPairsCost pol (M + 1) s X Y)) = _
      rw [hmap, sumInt_map_add, sumInt_map_const, allStrings_length, int_natCast_two_pow]
      rw [sumInt_map_add]
      rw [sumInt_take_M M (fun u => sumInt ((allStrings M).map fun ys => runPairsCost pol M (stepDir true s false).2 u ys)),
          sumInt_take_M M (fun u => sumInt ((allStrings M).map fun ys => runPairsCost pol M (stepDir true s true).2 u ys))]
      change (2 ^ (M + 1) : Int) * ((2 ^ M : Int) * ((stepDir true s false).1 + (stepDir true s true).1)) +
          (2 * sumPairsCost pol M (stepDir true s false).2 +
           2 * sumPairsCost pol M (stepDir true s true).2) = _
      rw [sumPairs_eq_pow_sumTranscript pol M (stepDir true s false).2,
          sumPairs_eq_pow_sumTranscript pol M (stepDir true s true).2]
      rw [htr_tot, hpol]
      rw [Int.mul_add (2 ^ (M + 1) : Int), Int.mul_add (2 ^ (M + 1) : Int)]
      have ha (z : Int) : 2 * ((2 ^ M : Int) * z) = (2 ^ (M + 1) : Int) * z := by
        rw [← Int.mul_assoc, ← hpow2]
      rw [ha, ha]

theorem bellman_telescope {w : Nat} (pol : RawState w → Bool)
    (P : RawState w → Prop) (v : RawState w → Int) (S gap vMin : Int)
    (hS : 0 < S)
    (hStep : ∀ s b, P s → P (stepDir (pol s) s b).2)
    (hMin : ∀ s, P s → vMin ≤ v s)
    (hBell : ∀ s, P s →
      S * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1) +
        v (stepDir (pol s) s false).2 + v (stepDir (pol s) s true).2 ≤
      2 * v s + gap) :
    ∀ (M : Nat) (s : RawState w), P s →
      2 * S * sumTranscriptCost pol M s ≤
        (2 ^ M : Int) * ((M : Int) * gap + 2 * (v s - vMin))
  | 0, s, hs => by
    have hv := hMin s hs
    have h0 : sumTranscriptCost pol 0 s = 0 := rfl
    rw [h0]
    change 2 * S * 0 ≤ 1 * (0 * gap + 2 * (v s - vMin))
    omega
  | M + 1, s, hs => by
    have htr (b : Bool) :
        sumInt ((allStrings M).map fun ξ => runTranscript pol s (b :: ξ)) =
        (2 ^ M : Int) * (stepDir (pol s) s b).1 +
          sumTranscriptCost pol M (stepDir (pol s) s b).2 := by
      have hfn : (fun ξ => runTranscript pol s (b :: ξ)) =
          (fun ξ => (stepDir (pol s) s b).1 + runTranscript pol (stepDir (pol s) s b).2 ξ) := by
        funext ξ; rfl
      rw [hfn, sumInt_map_add, sumInt_map_const, allStrings_length, int_natCast_two_pow]
      rfl
    have htr_tot : sumTranscriptCost pol (M + 1) s =
        (2 ^ M : Int) * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1) +
        (sumTranscriptCost pol M (stepDir (pol s) s false).2 +
         sumTranscriptCost pol M (stepDir (pol s) s true).2) := by
      show sumInt ((allStrings (M + 1)).map fun ξ => runTranscript pol s ξ) = _
      rw [allStrings_succ M, List.map_append, sumInt_append, sumInt_map_map, sumInt_map_map]
      rw [htr false, htr true, Int.mul_add]
      omega
    have ihF := bellman_telescope pol P v S gap vMin hS hStep hMin hBell M
      (stepDir (pol s) s false).2 (hStep s false hs)
    have ihT := bellman_telescope pol P v S gap vMin hS hStep hMin hBell M
      (stepDir (pol s) s true).2 (hStep s true hs)
    have hb := hBell s hs
    have hpow_nonneg : (0 : Int) ≤ (2 ^ M : Int) := int_two_pow_nonneg M
    have hpow_succ : (2 ^ (M + 1) : Int) = 2 * (2 ^ M : Int) := int_two_pow_succ M
    have hM_succ : ((M + 1 : Nat) : Int) = (M : Int) + 1 := by omega
    let D : Int := (2 ^ M : Int)
    have hD_nonneg : 0 ≤ D := hpow_nonneg
    rw [htr_tot, Int.mul_add (2 * S)]
    have hL1 : 2 * S * (D * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1)) =
        D * (2 * (S * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1))) := by
      rw [← Int.mul_assoc, Int.mul_comm (2 * S) D, Int.mul_assoc D (2 * S), Int.mul_assoc 2 S]
    have hih_sum :
        2 * S * (sumTranscriptCost pol M (stepDir (pol s) s false).2 +
                 sumTranscriptCost pol M (stepDir (pol s) s true).2) ≤
        D * (2 * ((M : Int) * gap) + 2 * (v (stepDir (pol s) s false).2 + v (stepDir (pol s) s true).2) - 4 * vMin) := by
      have htmp : 2 * S * sumTranscriptCost pol M (stepDir (pol s) s false).2 +
          2 * S * sumTranscriptCost pol M (stepDir (pol s) s true).2 ≤
          D * ((M : Int) * gap + 2 * (v (stepDir (pol s) s false).2 - vMin)) +
          D * ((M : Int) * gap + 2 * (v (stepDir (pol s) s true).2 - vMin)) := by
        exact Int.add_le_add ihF ihT
      rw [Int.mul_add (2 * S)]
      have heq : D * ((M : Int) * gap + 2 * (v (stepDir (pol s) s false).2 - vMin)) +
          D * ((M : Int) * gap + 2 * (v (stepDir (pol s) s true).2 - vMin)) =
          D * (2 * ((M : Int) * gap) + 2 * (v (stepDir (pol s) s false).2 + v (stepDir (pol s) s true).2) - 4 * vMin) := by
        rw [← Int.mul_add]
        congr 1
        omega
      rw [← heq]
      exact htmp
    have hstep1 : 2 * S * ((2 ^ M : Int) * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1)) +
        2 * S * (sumTranscriptCost pol M (stepDir (pol s) s false).2 +
                 sumTranscriptCost pol M (stepDir (pol s) s true).2) ≤
        D * (2 * (S * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1)) +
             (2 * ((M : Int) * gap) + 2 * (v (stepDir (pol s) s false).2 + v (stepDir (pol s) s true).2) - 4 * vMin)) := by
      have h0 : 2 * S * ((2 ^ M : Int) * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1)) =
          D * (2 * (S * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1))) := hL1
      rw [h0, Int.mul_add D]
      exact Int.add_le_add_left hih_sum _
    have hinner_le :
        2 * (S * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1)) +
          (2 * ((M : Int) * gap) + 2 * (v (stepDir (pol s) s false).2 + v (stepDir (pol s) s true).2) - 4 * vMin) ≤
        2 * (((M + 1 : Nat) : Int) * gap + 2 * (v s - vMin)) := by
      rw [hM_succ, Int.add_mul, Int.one_mul]
      omega
    have hstep2 := Int.mul_le_mul_of_nonneg_left hinner_le hD_nonneg
    have hrhs : D * (2 * (((M + 1 : Nat) : Int) * gap + 2 * (v s - vMin))) =
        (2 ^ (M + 1) : Int) * (((M + 1 : Nat) : Int) * gap + 2 * (v s - vMin)) := by
      rw [hpow_succ, ← Int.mul_assoc, Int.mul_comm D 2]
    rw [hrhs] at hstep2
    exact Int.le_trans hstep1 hstep2

/-- Finite-length Master Theorem for Floating L-Frontier certificates. -/
theorem c91_master_finite {w : Nat} (pol : RawState w → Bool)
    (P : RawState w → Prop) (v : RawState w → Int) (S gap vMin vMax : Int)
    (hS : 0 < S)
    (hP0 : P (sEmpty w))
    (hStep : ∀ s b, P s → P (stepDir (pol s) s b).2)
    (hBounds : ∀ s, P s → vMin ≤ v s ∧ v s ≤ vMax)
    (hBell : ∀ s, P s →
      S * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1) +
        v (stepDir (pol s) s false).2 + v (stepDir (pol s) s true).2 ≤
      2 * v s + gap) :
    ∀ M : Nat,
      2 * S * sumMinAntiDiag M ≤
        (2 ^ (2 * M) : Int) * ((M : Int) * gap + 2 * (vMax - vMin)) := by
  intro M
  have hle_pairs : sumMinAntiDiag M ≤ sumPairsCost pol M (sEmpty w) := by
    unfold sumMinAntiDiag sumPairsCost
    apply sumInt_map_le
    intro X hX
    apply sumInt_map_le
    intro Y hY
    have h := runPairsCost_ge_minAntiDiag pol M (sEmpty w) [] [] X Y 0 (valid_sEmpty w)
      (Nat.le_of_eq (mem_allStrings_length hX).symm)
      (Nat.le_of_eq (mem_allStrings_length hY).symm)
    simpa using h
  have hmul : 2 * S * sumMinAntiDiag M ≤ 2 * S * sumPairsCost pol M (sEmpty w) :=
    Int.mul_le_mul_of_nonneg_left hle_pairs (by omega)
  rw [sumPairs_eq_pow_sumTranscript] at hmul
  have htel := bellman_telescope pol P v S gap vMin hS hStep (fun s hs => (hBounds s hs).1) hBell M (sEmpty w) hP0
  have hpow : (0 : Int) ≤ (2 ^ M : Int) := int_two_pow_nonneg M
  have htel_scaled := Int.mul_le_mul_of_nonneg_left htel hpow
  have hv0 : v (sEmpty w) - vMin ≤ vMax - vMin := by
    have := (hBounds (sEmpty w) hP0).2; omega
  have hrhs : (2 ^ M : Int) * ((2 ^ M : Int) * ((M : Int) * gap + 2 * (v (sEmpty w) - vMin))) ≤
      (2 ^ (2 * M) : Int) * ((M : Int) * gap + 2 * (vMax - vMin)) := by
    have hpp : (2 ^ M : Int) * (2 ^ M : Int) = (2 ^ (2 * M) : Int) := by
      rw [int_two_pow_add M M, show M + M = 2 * M by omega]
    rw [← Int.mul_assoc, hpp]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (int_two_pow_nonneg (2 * M))
  have hreass : 2 * S * ((2 ^ M : Int) * sumTranscriptCost pol M (sEmpty w)) =
      (2 ^ M : Int) * (2 * S * sumTranscriptCost pol M (sEmpty w)) := by
    rw [← Int.mul_assoc, Int.mul_comm (2 * S) (2 ^ M : Int), Int.mul_assoc]
  rw [hreass] at hmul
  exact Int.le_trans hmul (Int.le_trans htel_scaled hrhs)

end C91
