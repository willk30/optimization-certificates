import C91.Automaton

namespace C91

def flipRaw {w : Nat} (s : RawState w) : RawState w where
  R := s.R
  C := s.C
  xb := fun k => !s.xb k
  yb := fun k => !s.yb k

@[simp] theorem flipRaw_flipRaw {w : Nat} (s : RawState w) : flipRaw (flipRaw s) = s := by
  cases s with
  | mk R C xb yb =>
    simp only [flipRaw, Bool.not_not]

@[simp] theorem swapRaw_swapRaw {w : Nat} (s : RawState w) : swapRaw (swapRaw s) = s := by
  cases s; rfl

theorem flipRaw_swapRaw {w : Nat} (s : RawState w) :
    flipRaw (swapRaw s) = swapRaw (flipRaw s) := by
  cases s; rfl

private theorem stepNR_flip {w : Nat} (R : Fin (w + 1) → Option Int) (yb : Fin w → Bool)
    (x : Bool) (k : Nat) :
    stepNR R (fun i => !yb i) (!x) k = stepNR R yb x k := by
  rw [stepNR_eq R (fun i => !yb i) (!x) k]
  conv => rhs; rw [stepNR_eq R yb x k]
  by_cases hk : k < w
  · simp only [hk, ↓reduceDIte]
    have ih := stepNR_flip R yb x (k + 1)
    have hsub : ((!x) == (!yb ⟨k, hk⟩)) = (x == yb ⟨k, hk⟩) := by
      cases x <;> cases yb ⟨k, hk⟩ <;> rfl
    rw [ih, hsub]
  · simp only [hk, ↓reduceDIte]
termination_by w - k

private theorem shiftHist_flip {w : Nat} (xb : Fin w → Bool) (x : Bool) :
    shiftHist (fun k => !xb k) (!x) = fun k => !(shiftHist xb x k) := by
  funext k
  simp only [shiftHist]
  split <;> rfl

theorem stepX_flipRaw {w : Nat} (s : RawState w) (b : Bool) :
    stepX (flipRaw s) b =
      let res := stepX s (!b)
      (res.1, flipRaw res.2) := by
  have hb : b = !(!b) := (Bool.not_not b).symm
  conv => lhs; rw [hb]
  simp only [stepX, flipRaw]
  have hsh : shiftHist (fun k => !s.xb k) (!(!b)) = fun k => !shiftHist s.xb (!b) k :=
    shiftHist_flip s.xb (!b)
  simp only [stepNR_flip, hsh]

theorem stepY_flipRaw {w : Nat} (s : RawState w) (b : Bool) :
    stepY (flipRaw s) b =
      let res := stepY s (!b)
      (res.1, flipRaw res.2) := by
  simp only [stepY]
  rw [← flipRaw_swapRaw, stepX_flipRaw, flipRaw_swapRaw]

theorem stepDir_flipRaw {w : Nat} (dir : Bool) (s : RawState w) (b : Bool) :
    stepDir dir (flipRaw s) b =
      let res := stepDir dir s (!b)
      (res.1, flipRaw res.2) := by
  cases dir with
  | false => simpa [stepDir] using stepX_flipRaw s b
  | true => simpa [stepDir] using stepY_flipRaw s b

theorem stepDir_swapRaw {w : Nat} (dir : Bool) (s : RawState w) (b : Bool) :
    stepDir dir (swapRaw s) b =
      let res := stepDir (!dir) s b
      (res.1, swapRaw res.2) := by
  cases dir <;> simp [stepDir, stepY, swapRaw_swapRaw]

def applySym {w : Nat} (sw fl : Bool) (s : RawState w) : RawState w :=
  let s1 := if fl then flipRaw s else s
  if sw then swapRaw s1 else s1

theorem stepDir_applySym {w : Nat} (sw fl dir b : Bool) (s : RawState w) :
    stepDir (xor dir sw) (applySym sw fl s) (xor b fl) =
      let res := stepDir dir s b
      (res.1, applySym sw fl res.2) := by
  cases sw <;> cases fl <;> simp only [applySym, Bool.false_eq_true, ↓reduceIte]
  · cases dir <;> cases b <;> rfl
  · rw [show xor b true = !b by cases b <;> rfl, show xor dir false = dir by cases dir <;> rfl]
    simpa using stepDir_flipRaw dir s (!b)
  · rw [show xor dir true = !dir by cases dir <;> rfl, show xor b false = b by cases b <;> rfl]
    simpa using stepDir_swapRaw (!dir) s b
  · rw [show xor dir true = !dir by cases dir <;> rfl, show xor b true = !b by cases b <;> rfl]
    rw [stepDir_swapRaw, stepDir_flipRaw]
    simp

/-- Quotient Bellman lifting theorem (scoped to a certificate predicate `InCert : K → Prop`):
if every state whose Klein-4 invariant key satisfies `InCert` also maps both canonical
children under `pi` back into `InCert` and satisfies the Bellman inequality, then under the
lifted raw policy `fun s => xor (pi (keyOf s)) (canonSym s).1`, `fun s => InCert (keyOf s)`
is closed and satisfies the Bellman inequality at every step. -/
theorem bellman_lift_from_quotient {w : Nat} {K : Type}
    (keyOf : RawState w → K)
    (canonSym : RawState w → Bool × Bool)
    (hInv : ∀ sw fl s, keyOf (applySym sw fl s) = keyOf s)
    (InCert : K → Prop)
    (pi : K → Bool) (v : K → Int) (S gap : Int)
    (hCan : ∀ s : RawState w, InCert (keyOf s) →
      let (sw, fl) := canonSym s
      let cs := applySym sw fl s
      let act := pi (keyOf s)
      let r0 := stepDir act cs false
      let r1 := stepDir act cs true
      InCert (keyOf r0.2) ∧ InCert (keyOf r1.2) ∧
        S * (r0.1 + r1.1) + v (keyOf r0.2) + v (keyOf r1.2) ≤ 2 * v (keyOf s) + gap) :
    ∀ s : RawState w, InCert (keyOf s) →
      let actRaw := xor (pi (keyOf s)) (canonSym s).1
      let r0 := stepDir actRaw s false
      let r1 := stepDir actRaw s true
      InCert (keyOf r0.2) ∧ InCert (keyOf r1.2) ∧
        S * (r0.1 + r1.1) + v (keyOf r0.2) + v (keyOf r1.2) ≤ 2 * v (keyOf s) + gap := by
  intro s hs
  have hc := hCan s hs
  cases hcsym : canonSym s with
  | mk sw fl =>
    simp only [hcsym] at hc ⊢
    have h0 := stepDir_applySym sw fl (xor (pi (keyOf s)) sw) false s
    have h1 := stepDir_applySym sw fl (xor (pi (keyOf s)) sw) true s
    have hact : xor (xor (pi (keyOf s)) sw) sw = pi (keyOf s) := by
      cases pi (keyOf s) <;> cases sw <;> rfl
    rw [hact] at h0 h1
    cases fl with
    | false =>
      have hf : xor false false = false := rfl
      have ht : xor true false = true := rfl
      rw [hf] at h0; rw [ht] at h1
      have hc0 : (stepDir (xor (pi (keyOf s)) sw) s false).1 =
          (stepDir (pi (keyOf s)) (applySym sw false s) false).1 := by
        rw [h0]
      have hc1 : (stepDir (xor (pi (keyOf s)) sw) s true).1 =
          (stepDir (pi (keyOf s)) (applySym sw false s) true).1 := by
        rw [h1]
      have hv0 : keyOf (stepDir (xor (pi (keyOf s)) sw) s false).2 =
          keyOf (stepDir (pi (keyOf s)) (applySym sw false s) false).2 := by
        rw [h0]; exact (hInv sw false _).symm
      have hv1 : keyOf (stepDir (xor (pi (keyOf s)) sw) s true).2 =
          keyOf (stepDir (pi (keyOf s)) (applySym sw false s) true).2 := by
        rw [h1]; exact (hInv sw false _).symm
      rw [hc0, hc1, hv0, hv1]
      exact hc
    | true =>
      have hf : xor false true = true := rfl
      have ht : xor true true = false := rfl
      rw [hf] at h0; rw [ht] at h1
      have hc0 : (stepDir (xor (pi (keyOf s)) sw) s false).1 =
          (stepDir (pi (keyOf s)) (applySym sw true s) true).1 := by
        rw [h0]
      have hc1 : (stepDir (xor (pi (keyOf s)) sw) s true).1 =
          (stepDir (pi (keyOf s)) (applySym sw true s) false).1 := by
        rw [h1]
      have hv0 : keyOf (stepDir (xor (pi (keyOf s)) sw) s false).2 =
          keyOf (stepDir (pi (keyOf s)) (applySym sw true s) true).2 := by
        rw [h0]; exact (hInv sw true _).symm
      have hv1 : keyOf (stepDir (xor (pi (keyOf s)) sw) s true).2 =
          keyOf (stepDir (pi (keyOf s)) (applySym sw true s) false).2 := by
        rw [h1]; exact (hInv sw true _).symm
      rw [hc0, hc1, hv0, hv1]
      rw [Int.add_comm (stepDir (pi (keyOf s)) (applySym sw true s) true).1
          (stepDir (pi (keyOf s)) (applySym sw true s) false).1]
      refine ⟨hc.2.1, hc.1, ?_⟩
      omega

end C91
