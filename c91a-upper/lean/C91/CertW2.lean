import C91.Bellman
import C91.CertW2Data

namespace C91

def packOptW2 : Option Int → Nat
  | none => 63
  | some v => (v + 20).toNat

def unpackOptW2 (e : Nat) : Option Int :=
  if e == 63 then none else some ((e : Int) - 20)

def validOptW2 : Option Int → Bool
  | none => true
  | some v => decide (-20 ≤ v ∧ v ≤ 42)

def validBoundsW2 (s : RawState 2) : Bool :=
  decide (s.R 0 = some 0 ∧ s.C 0 = some 0) &&
  validOptW2 (s.R 1) && validOptW2 (s.R 2) &&
  validOptW2 (s.C 1) && validOptW2 (s.C 2)

def packSideW2 (f : Fin 3 → Option Int) (bits : Fin 2 → Bool) : Nat :=
  let e1 := packOptW2 (f 1)
  let e2 := packOptW2 (f 2)
  let b0 := if bits 0 then 1 else 0
  let b1 := if bits 1 then 2 else 0
  (e1 * 64 + e2) * 4 + b1 + b0

def packKeyW2 (s : RawState 2) : Nat × Nat :=
  (packSideW2 s.R s.xb, packSideW2 s.C s.yb)

def unpackSideW2 (word : Nat) : (Fin 3 → Option Int) × (Fin 2 → Bool) :=
  let b0 := (word % 2) == 1
  let b1 := ((word / 2) % 2) == 1
  let e2 := (word / 4) % 64
  let e1 := (word / 256) % 64
  (fun k => match k.val with | 0 => some 0 | 1 => unpackOptW2 e1 | _ => unpackOptW2 e2,
   fun k => match k.val with | 0 => b0 | _ => b1)

def unpackKeyW2 (k : Nat × Nat) : RawState 2 :=
  let pr := unpackSideW2 k.1
  let pc := unpackSideW2 k.2
  { R := pr.1, C := pc.1, xb := pr.2, yb := pc.2 }

def ltKeyW2 (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def canonW2 (s : RawState 2) : (Nat × Nat) × Bool × Bool :=
  let r0 := packSideW2 s.R s.xb
  let c0 := packSideW2 s.C s.yb
  let r1 := packSideW2 s.R (fun k => !s.xb k)
  let c1 := packSideW2 s.C (fun k => !s.yb k)
  let p0 : (Nat × Nat) × Bool × Bool := ((r0, c0), false, false)
  let p1 : (Nat × Nat) × Bool × Bool := ((r1, c1), false, true)
  let p2 : (Nat × Nat) × Bool × Bool := ((c0, r0), true, false)
  let p3 : (Nat × Nat) × Bool × Bool := ((c1, r1), true, true)
  let m1 := if ltKeyW2 p1.1 p0.1 then p1 else p0
  let m2 := if ltKeyW2 p2.1 m1.1 then p2 else m1
  if ltKeyW2 p3.1 m2.1 then p3 else m2

def keyOfW2 (s : RawState 2) : Nat × Nat := (canonW2 s).1
def canonSymW2 (s : RawState 2) : Bool × Bool := (canonW2 s).2

theorem validOptW2_unpack {o : Option Int} (h : validOptW2 o = true) :
    unpackOptW2 (packOptW2 o) = o := by
  cases o with
  | none => rfl
  | some v =>
    simp only [validOptW2, decide_eq_true_eq] at h
    simp only [packOptW2, unpackOptW2]
    have hlt : (v + 20).toNat < 63 := by omega
    have hne : ((v + 20).toNat == 63) = false := by
      cases heq : ((v + 20).toNat == 63)
      · rfl
      · simp at heq; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    omega

theorem packOptW2_lt {o : Option Int} (h : validOptW2 o = true) :
    packOptW2 o < 64 := by
  cases o with
  | none => decide
  | some v =>
    simp only [validOptW2, decide_eq_true_eq] at h
    simp only [packOptW2]
    omega

theorem unpack_pack_w2 (s : RawState 2) (h : validBoundsW2 s = true) :
    unpackKeyW2 (packKeyW2 s) = s := by
  simp only [validBoundsW2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hr0, hc0⟩, hr1⟩, hr2⟩, hc1⟩, hc2⟩ := h
  have hside (f : Fin 3 → Option Int) (bits : Fin 2 → Bool)
      (hf0 : f 0 = some 0) (hf1 : validOptW2 (f 1) = true) (hf2 : validOptW2 (f 2) = true) :
      unpackSideW2 (packSideW2 f bits) = (f, bits) := by
    have h1 := packOptW2_lt hf1
    have h2 := packOptW2_lt hf2
    have hu1 := validOptW2_unpack hf1
    have hu2 := validOptW2_unpack hf2
    simp only [unpackSideW2, packSideW2]
    have hb0 : (((packOptW2 (f 1) * 64 + packOptW2 (f 2)) * 4 + (if bits 1 then 2 else 0) +
        (if bits 0 then 1 else 0)) % 2 == 1) = bits 0 := by
      cases bits 0 <;> cases bits 1 <;> simp <;> omega
    have hb1 : ((((packOptW2 (f 1) * 64 + packOptW2 (f 2)) * 4 + (if bits 1 then 2 else 0) +
        (if bits 0 then 1 else 0)) / 2) % 2 == 1) = bits 1 := by
      cases bits 0 <;> cases bits 1 <;> simp <;> omega
    have he2 : (((packOptW2 (f 1) * 64 + packOptW2 (f 2)) * 4 + (if bits 1 then 2 else 0) +
        (if bits 0 then 1 else 0)) / 4) % 64 = packOptW2 (f 2) := by
      cases bits 0 <;> cases bits 1 <;> simp <;> omega
    have he1 : (((packOptW2 (f 1) * 64 + packOptW2 (f 2)) * 4 + (if bits 1 then 2 else 0) +
        (if bits 0 then 1 else 0)) / 256) % 64 = packOptW2 (f 1) := by
      cases bits 0 <;> cases bits 1 <;> simp <;> omega
    rw [hb0, hb1, he2, he1, hu1, hu2]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · match k with
      | ⟨0, _⟩ => exact hf0.symm
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
    · match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  have hsR := hside s.R s.xb hr0 hr1 hr2
  have hsC := hside s.C s.yb hc0 hc1 hc2
  cases s
  simp only [unpackKeyW2, packKeyW2]
  rw [hsR, hsC]

theorem packKeyW2_canonSym (s : RawState 2) :
    packKeyW2 (applySym (canonSymW2 s).1 (canonSymW2 s).2 s) = keyOfW2 s := by
  simp only [keyOfW2, canonSymW2, canonW2]
  split <;> split <;> split <;> rfl

theorem validBoundsW2_applySym (sw fl : Bool) (s : RawState 2) :
    validBoundsW2 (applySym sw fl s) = validBoundsW2 s := by
  cases sw <;> cases fl
  · rfl
  · rfl
  · simp only [applySym, Bool.false_eq_true, ↓reduceIte, swapRaw, validBoundsW2]
    have h0 : decide (s.C 0 = some 0 ∧ s.R 0 = some 0) = decide (s.R 0 = some 0 ∧ s.C 0 = some 0) := by
      simp [And.comm]
    rw [h0]
    cases validOptW2 (s.R 1) <;> cases validOptW2 (s.R 2) <;>
      cases validOptW2 (s.C 1) <;> cases validOptW2 (s.C 2) <;> simp
  · simp only [applySym, ↓reduceIte, swapRaw, flipRaw, validBoundsW2]
    have h0 : decide (s.C 0 = some 0 ∧ s.R 0 = some 0) = decide (s.R 0 = some 0 ∧ s.C 0 = some 0) := by
      simp [And.comm]
    rw [h0]
    cases validOptW2 (s.R 1) <;> cases validOptW2 (s.R 2) <;>
      cases validOptW2 (s.C 1) <;> cases validOptW2 (s.C 2) <;> simp

private def minKey2 (a b : Nat × Nat) : Nat × Nat :=
  if ltKeyW2 b a then b else a

private theorem ltKeyW2_iff (a b : Nat × Nat) :
    ltKeyW2 a b = true ↔ (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
  simp [ltKeyW2]

private theorem minKey2_comm (a b : Nat × Nat) : minKey2 a b = minKey2 b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  dsimp only [minKey2]
  by_cases hba : ltKeyW2 (b1, b2) (a1, a2) = true <;>
    by_cases hab : ltKeyW2 (a1, a2) (b1, b2) = true <;>
    simp only [hba, hab, Bool.false_eq_true, ↓reduceIte] <;>
    first
    | rfl
    | (simp only [ltKeyW2_iff] at hba hab; omega)
    | (simp only [ltKeyW2_iff] at hba hab
       by_cases h1 : a1 = b1 <;> exact Prod.ext (by omega) (by omega))

private theorem minKey2_assoc (a b c : Nat × Nat) :
    minKey2 (minKey2 a b) c = minKey2 a (minKey2 b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  dsimp only [minKey2]
  by_cases hba : ltKeyW2 (b1, b2) (a1, a2) = true <;>
    by_cases hcb : ltKeyW2 (c1, c2) (b1, b2) = true <;>
    by_cases hca : ltKeyW2 (c1, c2) (a1, a2) = true <;>
    simp only [hba, hcb, hca, Bool.false_eq_true, ↓reduceIte] <;>
    first
    | rfl
    | (simp only [ltKeyW2_iff] at hba hcb hca
       by_cases h1 : a1 = b1 <;> by_cases h2 : b1 = c1 <;> by_cases h3 : a1 = c1 <;> omega)

theorem keyOfW2_eq_min (s : RawState 2) :
    let r0 := packSideW2 s.R s.xb
    let c0 := packSideW2 s.C s.yb
    let r1 := packSideW2 s.R (fun k => !s.xb k)
    let c1 := packSideW2 s.C (fun k => !s.yb k)
    keyOfW2 s = minKey2 (minKey2 (minKey2 (r0, c0) (r1, c1)) (c0, r0)) (c1, r1) := by
  simp only [keyOfW2, canonW2, minKey2]
  split <;> split <;> split <;> rfl

theorem keyOfW2_applySym (sw fl : Bool) (s : RawState 2) :
    keyOfW2 (applySym sw fl s) = keyOfW2 s := by
  have hflip (x : RawState 2) : keyOfW2 (flipRaw x) = keyOfW2 x := by
    rw [keyOfW2_eq_min, keyOfW2_eq_min]
    have hfl : (fun k => !(!x.xb k)) = x.xb := funext fun k => Bool.not_not _
    have hfl2 : (fun k => !(!x.yb k)) = x.yb := funext fun k => Bool.not_not _
    simp only [flipRaw, hfl, hfl2]
    rw [minKey2_comm (packSideW2 x.R _, packSideW2 x.C _) (packSideW2 x.R x.xb, packSideW2 x.C x.yb)]
    rw [minKey2_assoc, minKey2_assoc,
      minKey2_comm (packSideW2 x.C _, packSideW2 x.R _) (packSideW2 x.C x.yb, packSideW2 x.R x.xb)]
    rw [← minKey2_assoc, ← minKey2_assoc]
  have hswap (x : RawState 2) : keyOfW2 (swapRaw x) = keyOfW2 x := by
    rw [keyOfW2_eq_min, keyOfW2_eq_min]
    simp only [swapRaw]
    have h1 (a b c d : Nat × Nat) :
        minKey2 (minKey2 (minKey2 c d) a) b = minKey2 (minKey2 (minKey2 a b) c) d := by
      rw [minKey2_assoc (minKey2 c d) a b, minKey2_comm (minKey2 c d) (minKey2 a b),
        ← minKey2_assoc (minKey2 a b) c d]
    exact h1 _ _ _ _
  cases sw <;> cases fl <;> simp [applySym]
  · exact hflip s
  · exact hswap s
  · rw [hswap, hflip]

def findRowW2? (k : Nat × Nat) : Option W2Row :=
  certW2Rows.find? fun r => r.keyLo == k.1 && r.keyHi == k.2

def vKeyW2 (k : Nat × Nat) : Int :=
  match findRowW2? k with | some r => r.v | none => 0

def piKeyW2 (k : Nat × Nat) : Bool :=
  match findRowW2? k with | some r => r.pi | none => false

def checkRowW2 (row : W2Row) : Bool :=
  decide (0 ≤ row.v ∧ row.v ≤ w2VMax) &&
  decide (findRowW2? (row.keyLo, row.keyHi) = some row) &&
  let cs := unpackKeyW2 (row.keyLo, row.keyHi)
  validBoundsW2 cs &&
  decide (packKeyW2 cs = (row.keyLo, row.keyHi)) &&
  let r0 := stepDir row.pi cs false
  let r1 := stepDir row.pi cs true
  validBoundsW2 r0.2 && validBoundsW2 r1.2 &&
  match certW2Rows[row.n0]?, certW2Rows[row.n1]? with
  | some row0, some row1 =>
    decide ((row0.keyLo, row0.keyHi) = keyOfW2 r0.2 ∧
            (row1.keyLo, row1.keyHi) = keyOfW2 r1.2 ∧
            w2S * (r0.1 + r1.1) + row0.v + row1.v ≤ 2 * row.v + w2Gap)
  | _, _ => false

def checkCertW2 : Bool :=
  validBoundsW2 (sEmpty 2) &&
  (match certW2Rows[0]? with
   | some r0 => decide ((r0.keyLo, r0.keyHi) = keyOfW2 (sEmpty 2))
   | none => false) &&
  certW2Rows.all checkRowW2

theorem checkCertW2_ok : checkCertW2 = true := by
  decide

def InCertW2 (k : Nat × Nat) : Prop :=
  ∃ r ∈ certW2Rows, (r.keyLo, r.keyHi) = k

private theorem andb_left {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b ▸ h).1

private theorem andb_right {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b ▸ h).2

private theorem mem_certW2_row_ok {r : W2Row} (hr : r ∈ certW2Rows) :
    checkRowW2 r = true :=
  List.all_eq_true.mp (andb_right checkCertW2_ok) r hr

/-- Unconditional kernel-checked finite bound for `w = 2` (`C_91 ≤ 34024004 / 100000000 = 8506001 / 25000000`):
for every string length `M : Nat`, the sum of minimum anti-diagonal edit distances over all
`2^(2M)` pairs of binary strings of length `M` is bounded explicitly. -/
theorem c91_w2_unconditional (M : Nat) :
    2 * w2S * sumMinAntiDiag M ≤ (2 ^ (2 * M) : Int) * ((M : Int) * w2Gap + 2 * w2VMax) := by
  have hs0 : validBoundsW2 (sEmpty 2) = true := andb_left (andb_left checkCertW2_ok)
  have hr0 : (match certW2Rows[0]? with
      | some r0 => decide ((r0.keyLo, r0.keyHi) = keyOfW2 (sEmpty 2))
      | none => false) = true := andb_right (andb_left checkCertW2_ok)
  have hall : ∀ r ∈ certW2Rows, checkRowW2 r = true := List.all_eq_true.mp (andb_right checkCertW2_ok)
  have h0_mem : InCertW2 (keyOfW2 (sEmpty 2)) := by
    cases hget : certW2Rows[0]? with
    | none => simp [hget] at hr0
    | some row0 =>
      simp only [hget, decide_eq_true_eq] at hr0
      exact ⟨row0, List.mem_of_getElem? hget, hr0⟩
  let P : RawState 2 → Prop := fun s => validBoundsW2 s = true ∧ InCertW2 (keyOfW2 s)
  let pol : RawState 2 → Bool := fun s => xor (piKeyW2 (keyOfW2 s)) (canonSymW2 s).1
  have hP0 : P (sEmpty 2) := ⟨hs0, h0_mem⟩
  have hRowData : ∀ r ∈ certW2Rows,
      findRowW2? (r.keyLo, r.keyHi) = some r ∧ 0 ≤ r.v ∧ r.v ≤ w2VMax := by
    intro r hr
    have hcr : checkRowW2 r = true := hall r hr
    dsimp only [checkRowW2] at hcr
    have hbv := of_decide_eq_true (andb_left (andb_left hcr))
    have hfr := of_decide_eq_true (andb_right (andb_left hcr))
    exact ⟨hfr, hbv.1, hbv.2⟩
  have hBounds : ∀ s, P s → (0 : Int) ≤ vKeyW2 (keyOfW2 s) ∧ vKeyW2 (keyOfW2 s) ≤ w2VMax := by
    intro s hs
    obtain ⟨r, hr_mem, hr_key⟩ := hs.2
    obtain ⟨hfind, hv0, hvm⟩ := hRowData r hr_mem
    simp only [vKeyW2, ← hr_key, hfind]
    exact ⟨hv0, hvm⟩
  have hRaw : ∀ s : RawState 2, P s →
      P (stepDir (pol s) s false).2 ∧ P (stepDir (pol s) s true).2 ∧
      w2S * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1) +
        vKeyW2 (keyOfW2 (stepDir (pol s) s false).2) +
        vKeyW2 (keyOfW2 (stepDir (pol s) s true).2) ≤
        2 * vKeyW2 (keyOfW2 s) + w2Gap := by
    intro s hs
    obtain ⟨hvb_s, r, hr_mem, hr_key⟩ := hs
    let sw := (canonSymW2 s).1
    let fl := (canonSymW2 s).2
    let cs := applySym sw fl s
    have hcs_valid : validBoundsW2 cs = true := by
      dsimp [cs]; rw [validBoundsW2_applySym]; exact hvb_s
    have hcs_eq : cs = unpackKeyW2 (r.keyLo, r.keyHi) := by
      have h1 := (unpack_pack_w2 cs hcs_valid).symm
      rw [packKeyW2_canonSym s, ← hr_key] at h1
      exact h1
    have hcr : checkRowW2 r = true := hall r hr_mem
    dsimp only [checkRowW2] at hcr
    have hfind_r := of_decide_eq_true (andb_right (andb_left hcr))
    have hright := andb_right (andb_right hcr)
    have hvb0 := andb_left (andb_left hright)
    have hvb1 := andb_right (andb_left hright)
    have hmatch := andb_right hright
    rw [← hcs_eq] at hvb0 hvb1 hmatch
    cases hg0 : certW2Rows[r.n0]? with
    | none => simp [hg0] at hmatch
    | some row0 =>
      cases hg1 : certW2Rows[r.n1]? with
      | none => simp [hg0, hg1] at hmatch
      | some row1 =>
        simp only [hg0, hg1, decide_eq_true_eq] at hmatch
        rcases hmatch with ⟨hk0, hk1, hbell_r⟩
        have hmem0 : row0 ∈ certW2Rows := List.mem_of_getElem? hg0
        have hmem1 : row1 ∈ certW2Rows := List.mem_of_getElem? hg1
        have hf0 := (hRowData row0 hmem0).1
        have hf1 := (hRowData row1 hmem1).1
        have hpi : piKeyW2 (keyOfW2 s) = r.pi := by simp only [piKeyW2, ← hr_key, hfind_r]
        have hv_s : vKeyW2 (keyOfW2 s) = r.v := by simp only [vKeyW2, ← hr_key, hfind_r]
        have hv_c0 : vKeyW2 (keyOfW2 (stepDir r.pi cs false).2) = row0.v := by
          simp only [vKeyW2, ← hk0, hf0]
        have hv_c1 : vKeyW2 (keyOfW2 (stepDir r.pi cs true).2) = row1.v := by
          simp only [vKeyW2, ← hk1, hf1]
        have hxpol : xor (pol s) sw = r.pi := by
          have hp : pol s = xor r.pi sw := by simp [pol, hpi, sw]
          rw [hp]; cases r.pi <;> cases sw <;> rfl
        have hstepF := stepDir_applySym sw fl (pol s) false s
        have hstepT := stepDir_applySym sw fl (pol s) true s
        rw [hxpol] at hstepF hstepT
        change stepDir r.pi cs (xor false fl) = _ at hstepF
        change stepDir r.pi cs (xor true fl) = _ at hstepT
        cases hfl : fl with
        | false =>
          rw [hfl] at hstepF hstepT
          have hf_eq : xor false false = false := rfl
          have ht_eq : xor true false = true := rfl
          rw [hf_eq] at hstepF; rw [ht_eq] at hstepT
          have hsndF : applySym sw false (stepDir (pol s) s false).2 = (stepDir r.pi cs false).2 := by
            simpa using (congrArg Prod.snd hstepF).symm
          have hsndT : applySym sw false (stepDir (pol s) s true).2 = (stepDir r.pi cs true).2 := by
            simpa using (congrArg Prod.snd hstepT).symm
          have hvb_r0 : validBoundsW2 (stepDir (pol s) s false).2 = true := by
            rw [← validBoundsW2_applySym sw false, hsndF]; exact hvb0
          have hvb_r1 : validBoundsW2 (stepDir (pol s) s true).2 = true := by
            rw [← validBoundsW2_applySym sw false, hsndT]; exact hvb1
          have hk_r0 : keyOfW2 (stepDir (pol s) s false).2 = keyOfW2 (stepDir r.pi cs false).2 := by
            rw [← keyOfW2_applySym sw false, hsndF]
          have hk_r1 : keyOfW2 (stepDir (pol s) s true).2 = keyOfW2 (stepDir r.pi cs true).2 := by
            rw [← keyOfW2_applySym sw false, hsndT]
          have hc_r0 : (stepDir (pol s) s false).1 = (stepDir r.pi cs false).1 :=
            (congrArg Prod.fst hstepF).symm
          have hc_r1 : (stepDir (pol s) s true).1 = (stepDir r.pi cs true).1 :=
            (congrArg Prod.fst hstepT).symm
          refine ⟨⟨hvb_r0, row0, hmem0, ?_⟩, ⟨hvb_r1, row1, hmem1, ?_⟩, ?_⟩
          · rw [hk_r0, hk0]
          · rw [hk_r1, hk1]
          · rw [hc_r0, hc_r1, hk_r0, hk_r1, hv_c0, hv_c1, hv_s]
            exact hbell_r
        | true =>
          rw [hfl] at hstepF hstepT
          have hf_eq : xor false true = true := rfl
          have ht_eq : xor true true = false := rfl
          rw [hf_eq] at hstepF; rw [ht_eq] at hstepT
          have hsndF : applySym sw true (stepDir (pol s) s false).2 = (stepDir r.pi cs true).2 := by
            simpa using (congrArg Prod.snd hstepF).symm
          have hsndT : applySym sw true (stepDir (pol s) s true).2 = (stepDir r.pi cs false).2 := by
            simpa using (congrArg Prod.snd hstepT).symm
          have hvb_r0 : validBoundsW2 (stepDir (pol s) s false).2 = true := by
            rw [← validBoundsW2_applySym sw true, hsndF]; exact hvb1
          have hvb_r1 : validBoundsW2 (stepDir (pol s) s true).2 = true := by
            rw [← validBoundsW2_applySym sw true, hsndT]; exact hvb0
          have hk_r0 : keyOfW2 (stepDir (pol s) s false).2 = keyOfW2 (stepDir r.pi cs true).2 := by
            rw [← keyOfW2_applySym sw true, hsndF]
          have hk_r1 : keyOfW2 (stepDir (pol s) s true).2 = keyOfW2 (stepDir r.pi cs false).2 := by
            rw [← keyOfW2_applySym sw true, hsndT]
          have hc_r0 : (stepDir (pol s) s false).1 = (stepDir r.pi cs true).1 :=
            (congrArg Prod.fst hstepF).symm
          have hc_r1 : (stepDir (pol s) s true).1 = (stepDir r.pi cs false).1 :=
            (congrArg Prod.fst hstepT).symm
          refine ⟨⟨hvb_r0, row1, hmem1, ?_⟩, ⟨hvb_r1, row0, hmem0, ?_⟩, ?_⟩
          · rw [hk_r0, hk1]
          · rw [hk_r1, hk0]
          · rw [hc_r0, hc_r1, hk_r0, hk_r1, hv_c0, hv_c1, hv_s]
            rw [Int.add_comm (stepDir r.pi cs true).1 (stepDir r.pi cs false).1]
            omega
  have hStep : ∀ s b, P s → P (stepDir (pol s) s b).2 := by
    intro s b hs
    have hr := hRaw s hs
    cases b with
    | false => exact hr.1
    | true => exact hr.2.1
  have hBell : ∀ s, P s →
      w2S * ((stepDir (pol s) s false).1 + (stepDir (pol s) s true).1) +
        vKeyW2 (keyOfW2 (stepDir (pol s) s false).2) +
        vKeyW2 (keyOfW2 (stepDir (pol s) s true).2) ≤
      2 * vKeyW2 (keyOfW2 s) + w2Gap := fun s hs => (hRaw s hs).2.2
  have hmain := c91_master_finite pol P (fun s => vKeyW2 (keyOfW2 s)) w2S w2Gap 0 w2VMax
    (by decide) hP0 hStep hBounds hBell M
  simpa only [Int.sub_zero] using hmain

end C91
