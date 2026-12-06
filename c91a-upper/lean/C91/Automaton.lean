import C91.EditDist

namespace C91

def optAdd (o : Option Int) (d : Int) : Option Int :=
  o.map (· + d)

def optMin : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

theorem optAdd_eq_some {o : Option Int} {d v : Int} :
    optAdd o d = some v ↔ o = some (v - d) := by
  cases o with
  | none => simp [optAdd]
  | some a =>
    simp [optAdd]
    omega

theorem optMin_eq_some {a b : Option Int} {v : Int} :
    optMin a b = some v → a = some v ∨ b = some v := by
  cases a with
  | none =>
    cases b with
    | none => simp [optMin]
    | some y => intro h; exact Or.inr h
  | some x =>
    cases b with
    | none => intro h; exact Or.inl h
    | some y =>
      simp only [optMin, Option.some.injEq]
      intro h
      by_cases hle : x ≤ y
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

theorem optMin_some_left_isSome (x : Int) (b : Option Int) :
    ∃ v, optMin (some x) b = some v := by
  cases b with
  | none => exact ⟨x, rfl⟩
  | some y => exact ⟨min x y, rfl⟩

structure RawState (w : Nat) where
  R : Fin (w + 1) → Option Int
  C : Fin (w + 1) → Option Int
  xb : Fin w → Bool
  yb : Fin w → Bool

def sEmpty (w : Nat) : RawState w where
  R := fun k => if k.val = 0 then some 0 else none
  C := fun k => if k.val = 0 then some 0 else none
  xb := fun _ => false
  yb := fun _ => false

def stepNRGo {w : Nat} (R : Fin (w + 1) → Option Int) (yb : Fin w → Bool) (x : Bool) :
    Nat → Option Int
  | 0 => optAdd (R ⟨w, Nat.lt_succ_self w⟩) 1
  | rem + 1 =>
    let k := w - (rem + 1)
    if hk : k < w then
      let nextVal := stepNRGo R yb x rem
      let cLeft := optAdd (R ⟨k, Nat.lt_succ_of_lt hk⟩) 1
      let cIns := optAdd nextVal 1
      let subCost : Int := if x == yb ⟨k, hk⟩ then 0 else 1
      let cSub := optAdd (R ⟨k + 1, Nat.succ_lt_succ hk⟩) subCost
      optMin cLeft (optMin cIns cSub)
    else
      none

def stepNR {w : Nat} (R : Fin (w + 1) → Option Int) (yb : Fin w → Bool) (x : Bool) (k : Nat) :
    Option Int :=
  if k ≤ w then stepNRGo R yb x (w - k) else none

theorem stepNR_eq {w : Nat} (R : Fin (w + 1) → Option Int) (yb : Fin w → Bool) (x : Bool) (k : Nat) :
    stepNR R yb x k =
      if hk : k < w then
        let nextVal := stepNR R yb x (k + 1)
        let cLeft := optAdd (R ⟨k, Nat.lt_succ_of_lt hk⟩) 1
        let cIns := optAdd nextVal 1
        let subCost : Int := if x == yb ⟨k, hk⟩ then 0 else 1
        let cSub := optAdd (R ⟨k + 1, Nat.succ_lt_succ hk⟩) subCost
        optMin cLeft (optMin cIns cSub)
      else if hk_eq : k ≤ w then
        optAdd (R ⟨k, Nat.lt_succ_of_le hk_eq⟩) 1
      else
        none := by
  by_cases hk : k < w
  · have hle : k ≤ w := Nat.le_of_lt hk
    have hsub : w - k = (w - (k + 1)) + 1 := by omega
    have hkr : w - (w - (k + 1) + 1) = k := by omega
    simp only [stepNR, hle, ↓reduceIte, hk, show k + 1 ≤ w from hk]
    rw [hsub]
    dsimp only [stepNRGo]
    simp only [hkr, hk, ↓reduceDIte]
  · by_cases hk_eq : k ≤ w
    · have hw : k = w := by omega
      have hsub : w - k = 0 := by omega
      simp only [stepNR, hk_eq, ↓reduceIte, hk, ↓reduceDIte, hsub, stepNRGo]
      congr 1; congr 1; exact Fin.ext hw.symm
    · simp only [stepNR, hk_eq, ↓reduceIte, hk, ↓reduceDIte]

theorem stepNR_zero_some {w : Nat} (R : Fin (w + 1) → Option Int) (yb : Fin w → Bool) (x : Bool)
    (h0 : R ⟨0, Nat.zero_lt_succ w⟩ = some 0) :
    ∃ d0, stepNR R yb x 0 = some d0 ∧ (stepNR R yb x 0).getD 0 = d0 := by
  by_cases hw : 0 < w
  · rw [stepNR_eq]
    simp only [hw, ↓reduceDIte]
    have hl : optAdd (R ⟨0, Nat.lt_succ_of_lt hw⟩) 1 = some 1 := by
      change optAdd (R ⟨0, Nat.zero_lt_succ w⟩) 1 = some 1
      rw [h0]; rfl
    rw [hl]
    obtain ⟨d0, hd0⟩ := optMin_some_left_isSome 1 _
    exact ⟨d0, hd0, by rw [hd0]; rfl⟩
  · rw [stepNR_eq]
    have hle : 0 ≤ w := Nat.zero_le w
    simp only [hw, ↓reduceDIte, hle]
    have hl : optAdd (R ⟨0, Nat.lt_succ_of_le hle⟩) 1 = some 1 := by
      change optAdd (R ⟨0, Nat.zero_lt_succ w⟩) 1 = some 1
      rw [h0]; rfl
    rw [hl]
    exact ⟨1, rfl, rfl⟩

def shiftHist {w : Nat} (xb : Fin w → Bool) (x : Bool) : Fin w → Bool :=
  fun k => if k.val = 0 then x else xb ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) k.isLt⟩

def stepX {w : Nat} (s : RawState w) (x : Bool) : Int × RawState w :=
  let d0 := (stepNR s.R s.yb x 0).getD 0
  let Rn : Fin (w + 1) → Option Int := fun k =>
    if k.val = 0 then some 0 else optAdd (stepNR s.R s.yb x k.val) (-d0)
  let Cn : Fin (w + 1) → Option Int := fun k =>
    if k.val = 0 then some 0
    else if k.val = 1 then some (-d0)
    else optAdd (s.C ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) k.isLt⟩) (-d0)
  (d0, { R := Rn, C := Cn, xb := shiftHist s.xb x, yb := s.yb })

def swapRaw {w : Nat} (s : RawState w) : RawState w where
  R := s.C
  C := s.R
  xb := s.yb
  yb := s.xb

def stepY {w : Nat} (s : RawState w) (y : Bool) : Int × RawState w :=
  let res := stepX (swapRaw s) y
  (res.1, swapRaw res.2)

def stepDir {w : Nat} (dir : Bool) (s : RawState w) (b : Bool) : Int × RawState w :=
  if dir then stepY s b else stepX s b

structure ValidState (w : Nat) (X_rev Y_rev : List Bool) (B : Int) (s : RawState w) : Prop where
  r0 : s.R ⟨0, Nat.zero_lt_succ w⟩ = some 0
  c0 : s.C ⟨0, Nat.zero_lt_succ w⟩ = some 0
  xb_ok : ∀ k : Fin w, k.val < X_rev.length → X_rev[k.val]? = some (s.xb k)
  yb_ok : ∀ k : Fin w, k.val < Y_rev.length → Y_rev[k.val]? = some (s.yb k)
  r_ok : ∀ k : Fin (w + 1), ∀ r : Int, s.R k = some r →
    k.val ≤ Y_rev.length ∧ (editDistRev X_rev (Y_rev.drop k.val) : Int) ≤ B + r
  c_ok : ∀ k : Fin (w + 1), ∀ c : Int, s.C k = some c →
    k.val ≤ X_rev.length ∧ (editDistRev (X_rev.drop k.val) Y_rev : Int) ≤ B + c

theorem valid_corner_le {w : Nat} {X_rev Y_rev : List Bool} {B : Int} {s : RawState w}
    (hs : ValidState w X_rev Y_rev B s) :
    (editDistRev X_rev Y_rev : Int) ≤ B := by
  have h := (hs.r_ok ⟨0, Nat.zero_lt_succ w⟩ 0 hs.r0).2
  simpa using h

theorem valid_sEmpty (w : Nat) : ValidState w [] [] 0 (sEmpty w) where
  r0 := rfl
  c0 := rfl
  xb_ok := fun _ h => by simp at h
  yb_ok := fun _ h => by simp at h
  r_ok := fun k r hr => by
    simp only [sEmpty] at hr
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hr
      subst hr; simp [hk]
    · simp [hk] at hr
  c_ok := fun k c hc => by
    simp only [sEmpty] at hc
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hc
      subst hc; simp [hk]
    · simp [hk] at hc

private theorem list_drop_eq_getElem_cons {α : Type} {l : List α} {k : Nat} (hk : k < l.length) :
    l.drop k = l[k] :: l.drop (k + 1) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      rw [List.drop_succ_cons, ih hk]
      simp

private theorem list_getElem?_some_eq {α : Type} {l : List α} {k : Nat} {a : α}
    (hk : k < l.length) (h : l[k]? = some a) : l[k] = a := by
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at h
  exact h

private theorem stepNR_valid_aux {w : Nat} (s : RawState w) (X_rev Y_rev : List Bool) (B : Int) (x : Bool)
    (hs : ValidState w X_rev Y_rev B s) :
    ∀ (m k : Nat), w - k = m → (hk : k ≤ w) → ∀ v : Int,
      stepNR s.R s.yb x k = some v →
      k ≤ Y_rev.length ∧ (editDistRev (x :: X_rev) (Y_rev.drop k) : Int) ≤ B + v := by
  intro m
  induction m with
  | zero =>
    intro k hm hk v hv
    have hkw : ¬ k < w := by omega
    rw [stepNR_eq] at hv
    simp only [hkw, ↓reduceDIte, hk] at hv
    rw [optAdd_eq_some] at hv
    have hsub := hs.r_ok ⟨k, Nat.lt_succ_of_le hk⟩ (v - 1) hv
    dsimp only at hsub
    refine ⟨hsub.1, ?_⟩
    have hdel : (editDistRev (x :: X_rev) (Y_rev.drop k) : Int) ≤
        (editDistRev X_rev (Y_rev.drop k) : Int) + 1 := by
      exact_mod_cast editDistRev_del_left x X_rev (Y_rev.drop k)
    omega
  | succ m' ih =>
    intro k hm hk v hv
    have hkw : k < w := by omega
    rw [stepNR_eq] at hv
    simp only [hkw, ↓reduceDIte] at hv
    rcases optMin_eq_some hv with hr1 | hr2
    · rw [optAdd_eq_some] at hr1
      have hsub := hs.r_ok ⟨k, Nat.lt_succ_of_lt hkw⟩ (v - 1) hr1
      dsimp only at hsub
      refine ⟨hsub.1, ?_⟩
      have hdel : (editDistRev (x :: X_rev) (Y_rev.drop k) : Int) ≤
          (editDistRev X_rev (Y_rev.drop k) : Int) + 1 := by
        exact_mod_cast editDistRev_del_left x X_rev (Y_rev.drop k)
      omega
    · rcases optMin_eq_some hr2 with hr3 | hr4
      · rw [optAdd_eq_some] at hr3
        have hrec := ih (k + 1) (by omega) (Nat.succ_le_of_lt hkw) (v - 1) hr3
        have hlt : k < Y_rev.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hrec.1
        refine ⟨Nat.le_of_lt hlt, ?_⟩
        rw [list_drop_eq_getElem_cons hlt]
        have hdel : (editDistRev (x :: X_rev) (Y_rev[k] :: Y_rev.drop (k + 1)) : Int) ≤
            (editDistRev (x :: X_rev) (Y_rev.drop (k + 1)) : Int) + 1 := by
          exact_mod_cast editDistRev_del_right (x :: X_rev) Y_rev[k] (Y_rev.drop (k + 1))
        omega
      · rw [optAdd_eq_some] at hr4
        have hsub := hs.r_ok ⟨k + 1, Nat.succ_lt_succ hkw⟩ _ hr4
        dsimp only at hsub
        have hlt : k < Y_rev.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hsub.1
        refine ⟨Nat.le_of_lt hlt, ?_⟩
        have hyk : Y_rev[k] = s.yb ⟨k, hkw⟩ :=
          list_getElem?_some_eq hlt (hs.yb_ok ⟨k, hkw⟩ hlt)
        rw [list_drop_eq_getElem_cons hlt, hyk]
        have hesub : (editDistRev (x :: X_rev) (s.yb ⟨k, hkw⟩ :: Y_rev.drop (k + 1)) : Int) ≤
            (editDistRev X_rev (Y_rev.drop (k + 1)) : Int) +
              (if x == s.yb ⟨k, hkw⟩ then 0 else 1) := by
          have := editDistRev_sub x (s.yb ⟨k, hkw⟩) X_rev (Y_rev.drop (k + 1))
          split <;> simp_all <;> omega
        omega

theorem stepNR_valid {w : Nat} (s : RawState w) (X_rev Y_rev : List Bool) (B : Int) (x : Bool)
    (hs : ValidState w X_rev Y_rev B s) :
    ∀ k : Nat, (hk : k ≤ w) → ∀ v : Int,
      stepNR s.R s.yb x k = some v →
      k ≤ Y_rev.length ∧ (editDistRev (x :: X_rev) (Y_rev.drop k) : Int) ≤ B + v :=
  fun k hk v hv => stepNR_valid_aux s X_rev Y_rev B x hs (w - k) k rfl hk v hv

theorem valid_stepX {w : Nat} (s : RawState w) (X_rev Y_rev : List Bool) (B : Int) (x : Bool)
    (hs : ValidState w X_rev Y_rev B s) :
    ValidState w (x :: X_rev) Y_rev (B + (stepX s x).1) (stepX s x).2 := by
  obtain ⟨d0, hd0, hget⟩ := stepNR_zero_some s.R s.yb x hs.r0
  have hd0_valid := stepNR_valid s X_rev Y_rev B x hs 0 (Nat.zero_le w) d0 hd0
  simp only [List.drop_zero] at hd0_valid
  refine
    { r0 := by simp [stepX]
      c0 := by simp [stepX]
      xb_ok := fun k hk => by
        simp only [stepX, shiftHist]
        by_cases hk0 : k.val = 0
        · simp [hk0]
        · simp only [List.length_cons] at hk
          have hsub_len : k.val - 1 < X_rev.length := by omega
          have hsub := hs.xb_ok ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) k.isLt⟩ hsub_len
          dsimp only at hsub
          simp only [hk0, ↓reduceIte]
          conv => lhs; rw [show k.val = (k.val - 1) + 1 by omega]
          simpa using hsub
      yb_ok := fun k hk => by
        simpa [stepX] using hs.yb_ok k hk
      r_ok := fun k r hr => by
        simp only [stepX, hget] at hr
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte, Option.some.injEq] at hr
          subst hr
          refine ⟨by omega, ?_⟩
          simpa [stepX, hget, hk0] using hd0_valid.2
        · simp only [hk0, ↓reduceIte] at hr
          rw [optAdd_eq_some] at hr
          have hnr := stepNR_valid s X_rev Y_rev B x hs k.val (Nat.le_of_lt_succ k.isLt) (r + d0) (by simpa using hr)
          refine ⟨hnr.1, ?_⟩
          simp only [stepX, hget]
          omega
      c_ok := fun k c hc => by
        simp only [stepX, hget] at hc
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          refine ⟨by omega, ?_⟩
          simpa [stepX, hget, hk0] using hd0_valid.2
        · by_cases hk1 : k.val = 1
          · simp [hk1] at hc
            subst hc
            refine ⟨by simp [hk1], ?_⟩
            have hcorner := valid_corner_le hs
            simp only [hk1, List.drop_succ_cons, List.drop_zero, stepX, hget]
            omega
          · simp only [hk0, hk1, ↓reduceIte] at hc
            rw [optAdd_eq_some] at hc
            have hprev := hs.c_ok ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) k.isLt⟩ (c + d0) (by simpa using hc)
            dsimp only at hprev
            have hle : k.val ≤ (x :: X_rev).length := by
              simp only [List.length_cons]
              omega
            refine ⟨hle, ?_⟩
            have hdrop : (x :: X_rev).drop k.val = X_rev.drop (k.val - 1) := by
              conv => lhs; rw [show k.val = (k.val - 1) + 1 by omega]
              rfl
            rw [hdrop]
            simp only [stepX, hget]
            omega }

theorem valid_swapRaw {w : Nat} {X_rev Y_rev : List Bool} {B : Int} {s : RawState w}
    (hs : ValidState w X_rev Y_rev B s) :
    ValidState w Y_rev X_rev B (swapRaw s) where
  r0 := hs.c0
  c0 := hs.r0
  xb_ok := hs.yb_ok
  yb_ok := hs.xb_ok
  r_ok := fun k r hr => by
    have h := hs.c_ok k r hr
    exact ⟨h.1, by rw [editDistRev_swap]; exact h.2⟩
  c_ok := fun k c hc => by
    have h := hs.r_ok k c hc
    exact ⟨h.1, by rw [editDistRev_swap]; exact h.2⟩

theorem valid_stepY {w : Nat} (s : RawState w) (X_rev Y_rev : List Bool) (B : Int) (y : Bool)
    (hs : ValidState w X_rev Y_rev B s) :
    ValidState w X_rev (y :: Y_rev) (B + (stepY s y).1) (stepY s y).2 := by
  have h1 := valid_swapRaw hs
  have h2 := valid_stepX (swapRaw s) Y_rev X_rev B y h1
  have h3 := valid_swapRaw h2
  simpa [stepY] using h3

theorem valid_stepDir {w : Nat} (dir : Bool) (s : RawState w) (X_rev Y_rev : List Bool) (B : Int) (b : Bool)
    (hs : ValidState w X_rev Y_rev B s) :
    ValidState w (if dir then X_rev else b :: X_rev) (if dir then b :: Y_rev else Y_rev)
      (B + (stepDir dir s b).1) (stepDir dir s b).2 := by
  cases dir with
  | false => simpa [stepDir] using valid_stepX s X_rev Y_rev B b hs
  | true => simpa [stepDir] using valid_stepY s X_rev Y_rev B b hs

end C91
