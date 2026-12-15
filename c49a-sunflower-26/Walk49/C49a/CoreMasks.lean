module

/-!
# The finite families of the pure gluing block

The masks describe the host `X` (27 sets on eight points) and the pendant family `H`
(121 sets on eleven points), with the certificates used for the pure gluing part of the
block. Adapted from G. Du's `CoreMasks.lean`; the lists for the empty pendants of the
earlier blocks are not used here.
-/

@[expose] public section

namespace C49aSunflower.CoreMasks

/-- Bitwise subset predicate `a ⊆ b` on natural-number bitmasks. -/
def subMask (a b : Nat) : Bool :=
  (a &&& b) == a

/-- Bitwise `3`-sunflower / intersection-equality predicate `a ∩ b = a ∩ c = b ∩ c`. -/
def flowerMask (a b c : Nat) : Bool :=
  ((a &&& b) == (a &&& c)) && ((a &&& b) == (b &&& c))

theorem subMask_eq_true_iff (a b : Nat) :
    subMask a b = true ↔ ∀ k : Nat, a.testBit k = true → b.testBit k = true := by
  unfold subMask
  rw [beq_iff_eq]
  constructor
  · intro h k ha
    have hk := congrArg (fun n => n.testBit k) h
    rw [Nat.testBit_and, ha] at hk
    simpa using hk
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases ha : a.testBit k
    · simp
    · simp [h k ha]

theorem flowerMask_eq_true_iff (a b c : Nat) :
    flowerMask a b c = true ↔
      ∀ k : Nat,
        (a.testBit k && b.testBit k) = (a.testBit k && c.testBit k) ∧
        (a.testBit k && b.testBit k) = (b.testBit k && c.testBit k) := by
  unfold flowerMask
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩ k
    have hk1 := congrArg (fun n => n.testBit k) h1
    have hk2 := congrArg (fun n => n.testBit k) h2
    simp only [Nat.testBit_and] at hk1 hk2
    exact ⟨hk1, hk2⟩
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro k <;> simp only [Nat.testBit_and]
    · exact (h k).1
    · exact (h k).2

theorem flowerMask_comm12 (a b c : Nat) : flowerMask a b c = flowerMask b a c := by
  unfold flowerMask
  rw [Nat.and_comm a b]
  cases ((b &&& a) == (b &&& c)) <;> cases ((b &&& a) == (a &&& c)) <;> simp

theorem flowerMask_comm23 (a b c : Nat) : flowerMask a b c = flowerMask a c b := by
  unfold flowerMask
  rw [Nat.and_comm b c]
  cases h1 : ((a &&& b) == (a &&& c)) <;> cases h2 : ((a &&& b) == (c &&& b)) <;>
    cases h3 : ((a &&& c) == (a &&& b)) <;> cases h4 : ((a &&& c) == (c &&& b)) <;>
    simp_all [beq_iff_eq]

theorem flowerMask_comm13 (a b c : Nat) : flowerMask a b c = flowerMask c b a := by
  rw [flowerMask_comm12, flowerMask_comm23, flowerMask_comm12]

theorem flowerMask_self_left {a c : Nat} (h : flowerMask a a c = true) :
    subMask a c = true := by
  rw [subMask_eq_true_iff]
  rw [flowerMask_eq_true_iff] at h
  intro k ha
  have hk := (h k).1
  rw [ha] at hk
  simpa using hk.symm

theorem subMask_false_of_gt {a b : Nat} (h : b < a) : subMask a b = false := by
  cases hs : subMask a b with
  | false => rfl
  | true =>
    unfold subMask at hs
    have heq : (a &&& b) = a := beq_iff_eq.mp hs
    have hle : a ≤ b := heq ▸ Nat.and_le_right
    omega

theorem flowerMask_bit_one {a b c k : Nat} (h : flowerMask a b c = true)
    (ha : a.testBit k = true) (hb : b.testBit k = true) :
    c.testBit k = true := by
  have hk := ((flowerMask_eq_true_iff a b c).mp h k).1
  rw [ha, hb] at hk
  simpa using hk.symm

theorem flowerMask_bit_zero_of_tf {a b c k : Nat} (h : flowerMask a b c = true)
    (ha : a.testBit k = true) (hb : b.testBit k = false) :
    c.testBit k = false := by
  have hk := ((flowerMask_eq_true_iff a b c).mp h k).1
  rw [ha, hb] at hk
  simpa using hk.symm

theorem flowerMask_bit_zero_of_ft {a b c k : Nat} (h : flowerMask a b c = true)
    (ha : a.testBit k = false) (hb : b.testBit k = true) :
    c.testBit k = false := by
  have hk := ((flowerMask_eq_true_iff a b c).mp h k).2
  rw [ha, hb] at hk
  simpa using hk.symm

/-! ### Explicit Finite Families -/

/-- The `8`-point, `27`-set hemi-icosahedral (`ℝℙ²` `6`-vertex triangulation) host family.
Bit `0` = pendant `p₁`, bit `1` = pendant `p₂`, bit `2` = left port `u`, bit `3` = right port `v`,
bits `4..7` = remaining four core vertices. -/
def XList : List Nat :=
  [3, 30, 46, 53, 57, 77, 85, 90, 102, 105, 114, 124, 141, 150, 153, 165, 170, 178, 188, 198, 202, 209, 220, 225, 236, 244, 248]

/-- The `11`-point, `121`-set `[Cla2026]` affine-square family `H` on `ℤ/11ℤ` (bit `0` = root). -/
def HList : List Nat :=
  [127, 223, 233, 254, 285, 375, 379, 431, 443, 446, 463, 466, 487, 501, 508, 570, 583, 637, 671, 687, 701, 731, 750, 755, 757, 758, 815, 823, 859, 862, 875, 877, 886, 892, 919, 926, 932, 947, 953, 973, 974, 981, 985, 995, 1002, 1016, 1087, 1135, 1140, 1166, 1211, 1213, 1239, 1245, 1255, 1267, 1274, 1315, 1342, 1359, 1367, 1374, 1389, 1401, 1402, 1431, 1435, 1453, 1461, 1462, 1483, 1497, 1500, 1510, 1514, 1516, 1521, 1567, 1591, 1629, 1630, 1643, 1646, 1651, 1657, 1681, 1703, 1707, 1718, 1724, 1739, 1741, 1750, 1754, 1765, 1772, 1784, 1807, 1819, 1838, 1845, 1849, 1852, 1864, 1875, 1877, 1893, 1894, 1906, 1927, 1933, 1946, 1948, 1961, 1962, 1970, 1987, 1990, 2004, 2017, 2032]

/-- The `46` non-root `10`-bit masks of `H` avoiding root bit `0`. -/
def H0List : List Nat :=
  (HList.filter (fun m => !(m.testBit 0))).map (fun m => m >>> 1)

/-- The `75` non-root `10`-bit masks of `H` containing root bit `0`. -/
def H1List : List Nat :=
  (HList.filter (fun m => m.testBit 0)).map (fun m => m >>> 1)

/-- All `121` bits set (`2^121 - 1`). -/
def hAll : Nat := 2658455991569831745807614120560689151

/-- Precomputed `121`-bit column mask for bit `k < 11` of `HList`. -/
def hBit1 (k : Nat) : Nat :=
  match k with
  | 0 => 760168731680266406332019354221098487
  | 1 => 315291183136477167628498367161409515
  | 2 => 505891058730650114937064039540291259
  | 3 => 40259290218246099048586614079932383
  | 4 => 1711256466218495006045257343553694587
  | 5 => 2067111704391831284339831667160708077
  | 6 => 2576018294992405655523598392130501743
  | 7 => 2657807112880305373632641132998197134
  | 8 => 2658455833113657832862345942720872432
  | 9 => 2658455991569680630080232660657995776
  | 10 => 2658455991569831745807543751816511488
  | _ => 0

/-- Precomputed complement `121`-bit column mask for bit `k < 11` of `HList`. -/
def hBit0 (k : Nat) : Nat :=
  match k with
  | 0 => 1898287259889565339475594766339590664
  | 1 => 2343164808433354578179115753399279636
  | 2 => 2152564932839181630870550081020397892
  | 3 => 2618196701351585646759027506480756768
  | 4 => 947199525351336739762356777006994564
  | 5 => 591344287178000461467782453399981074
  | 6 => 82437696577426090284015728430187408
  | 7 => 648878689526372174972987562492017
  | 8 => 158456173912945268177839816719
  | 9 => 151115727381459902693375
  | 10 => 70368744177663
  | _ => 0

/-- Bitset of all indices `i < 121` whose mask `c = HList[i]` satisfies `flowerMask a b c`. -/
def hFlowerMask (a b : Nat) : Nat :=
  let step (acc : Nat) (k : Nat) : Nat :=
    match a.testBit k, b.testBit k with
    | true, true => acc &&& hBit1 k
    | true, false => acc &&& hBit0 k
    | false, true => acc &&& hBit0 k
    | false, false => acc
  (List.range 11).foldl step hAll

/-! ### Generic List Verification Checkers -/

def checkBoundsSorted (bound : Nat) (xs : List Nat) : Bool :=
  go xs
where
  go : List Nat → Bool
    | [] => true
    | [x] => decide (x < bound)
    | x :: y :: rest => decide (x < bound) && decide (x < y) && go (y :: rest)

def checkSpernerList : List Nat → Bool
  | [] => true
  | x :: rest => rest.all (fun y => !(subMask x y)) && checkSpernerList rest

def checkSFNaive (all : List Nat) : List Nat → Bool
  | [] => true
  | x :: rest =>
      rest.all (fun y => all.all (fun z => !(flowerMask x y z))) &&
      checkSFNaive all rest

def checkHBitCols : Bool :=
  (List.range 11).all fun k =>
    let rec go (i : Nat) : List Nat → Bool
      | [] => true
      | m :: rest =>
          ((hBit1 k).testBit i == m.testBit k) &&
          ((hBit0 k).testBit i == !(m.testBit k)) &&
          go (i + 1) rest
    go 0 HList

def checkHSFList : List Nat → Bool
  | [] => true
  | x :: rest => rest.all (fun y => hFlowerMask x y == 0) && checkHSFList rest

def checkHInter : Bool :=
  HList.all fun a => HList.all fun b => ((a >>> 1) &&& (b >>> 1)) != 0

/-! ### Pure-Kernel `decide +kernel` Certificates -/

theorem cert_X_sorted : checkBoundsSorted 256 XList = true := by decide +kernel
theorem cert_X_sperner : checkSpernerList XList = true := by decide +kernel
theorem cert_X_sf : checkSFNaive XList XList = true := by decide +kernel

theorem cert_H_sorted : checkBoundsSorted 2048 HList = true := by decide +kernel
theorem cert_H_sperner : checkSpernerList HList = true := by decide +kernel
theorem cert_H_cols : checkHBitCols = true := by decide +kernel
theorem cert_H_sf : checkHSFList HList = true := by decide +kernel
theorem cert_H_inter : checkHInter = true := by decide +kernel
theorem cert_H_len : HList.length = 121 := by decide +kernel
theorem cert_H0_len : H0List.length = 46 := by decide +kernel
theorem cert_H1_len : H1List.length = 75 := by decide +kernel

/-! ### Exact Soundness Theorems -/

private theorem go_bounds_sorted {bound : Nat} {xs : List Nat}
    (h : checkBoundsSorted.go bound xs = true) :
    (∀ x ∈ xs, x < bound) ∧ xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact ⟨fun _ hx => (by cases hx), List.Pairwise.nil⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [checkBoundsSorted.go, decide_eq_true_eq] at h
      exact ⟨fun z hz => (by cases hz with | head => exact h | tail _ hm => cases hm),
        List.pairwise_singleton _ _⟩
    | cons y ys =>
      simp only [checkBoundsSorted.go, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hx, hxy⟩, hrest⟩ := h
      obtain ⟨hb, hp⟩ := ih hrest
      constructor
      · intro z hz
        cases hz with
        | head => exact hx
        | tail _ hm => exact hb z hm
      · refine List.Pairwise.cons ?_ hp
        intro z hz
        cases hz with
        | head => exact hxy
        | tail _ hm =>
          have hyz : y < z := (List.pairwise_cons.mp hp).1 z hm
          omega

theorem X_lt {x : Nat} (hx : x ∈ XList) : x < 256 := (go_bounds_sorted cert_X_sorted).1 x hx
theorem X_pairwise : XList.Pairwise (· < ·) := (go_bounds_sorted cert_X_sorted).2
theorem X_nodup : XList.Nodup := X_pairwise.imp Nat.ne_of_lt

theorem H_lt {x : Nat} (hx : x ∈ HList) : x < 2048 := (go_bounds_sorted cert_H_sorted).1 x hx
theorem H_pairwise : HList.Pairwise (· < ·) := (go_bounds_sorted cert_H_sorted).2
theorem H_nodup : HList.Nodup := H_pairwise.imp Nat.ne_of_lt

private theorem checkSpernerList_spec {xs : List Nat} (hpw : xs.Pairwise (· < ·))
    (h : checkSpernerList xs = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, subMask a b = true → a = b := by
  induction xs with
  | nil => intro a ha; cases ha
  | cons x rest ih =>
    simp only [checkSpernerList, Bool.and_eq_true] at h
    have hpw_c := List.pairwise_cons.mp hpw
    intro a ha b hb hsub
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hb' =>
        have hnot := List.all_eq_true.mp h.1 b hb'
        simp [hsub] at hnot
    | tail _ ha' =>
      cases hb with
      | head =>
        have hf := subMask_false_of_gt (hpw_c.1 a ha')
        rw [hf] at hsub
        exact Bool.noConfusion hsub
      | tail _ hb' => exact ih hpw_c.2 h.2 a ha' b hb' hsub

theorem X_sperner : ∀ a ∈ XList, ∀ b ∈ XList, subMask a b = true → a = b :=
  checkSpernerList_spec X_pairwise cert_X_sperner

theorem H_sperner : ∀ a ∈ HList, ∀ b ∈ HList, subMask a b = true → a = b :=
  checkSpernerList_spec H_pairwise cert_H_sperner

private theorem checkSFNaive_spec {all xs : List Nat} (hpw : xs.Pairwise (· < ·))
    (h : checkSFNaive all xs = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, a < b → ∀ c ∈ all, flowerMask a b c = false := by
  induction xs with
  | nil => intro a ha; cases ha
  | cons x rest ih =>
    simp only [checkSFNaive, Bool.and_eq_true] at h
    have hpw_c := List.pairwise_cons.mp hpw
    intro a ha b hb hab c hc
    cases ha with
    | head =>
      cases hb with
      | head => omega
      | tail _ hb' =>
        have h1 := List.all_eq_true.mp h.1 b hb'
        have h2 := List.all_eq_true.mp h1 c hc
        simpa using h2
    | tail _ ha' =>
      cases hb with
      | head =>
        have := hpw_c.1 a ha'
        omega
      | tail _ hb' => exact ih hpw_c.2 h.2 a ha' b hb' hab c hc

private theorem strongSF_of_naive {xs : List Nat} (hpw : xs.Pairwise (· < ·))
    (hsp : ∀ a ∈ xs, ∀ b ∈ xs, subMask a b = true → a = b)
    (hsf : checkSFNaive xs xs = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, flowerMask a b c = true → a = b ∧ b = c := by
  intro a ha b hb c hc hfl
  by_cases hab : a = b
  · subst hab
    exact ⟨rfl, hsp a ha c hc (flowerMask_self_left hfl)⟩
  · rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have hf := checkSFNaive_spec hpw hsf a ha b hb hlt c hc
      rw [hf] at hfl
      exact Bool.noConfusion hfl
    · rw [flowerMask_comm12] at hfl
      have hf := checkSFNaive_spec hpw hsf b hb a ha hgt c hc
      rw [hf] at hfl
      exact Bool.noConfusion hfl

theorem X_strongSF : ∀ a ∈ XList, ∀ b ∈ XList, ∀ c ∈ XList, flowerMask a b c = true → a = b ∧ b = c :=
  strongSF_of_naive X_pairwise X_sperner cert_X_sf

/-! ### Soundness of the `11`-Bit Column Bitset Proof for `HList` -/

private theorem mem_HList_indexed {m : Nat} (hm : m ∈ HList) :
    ∃ idx, idx < 121 ∧ ∀ k < 11,
      (hBit1 k).testBit idx = m.testBit k ∧ (hBit0 k).testBit idx = !(m.testBit k) := by
  have hgo : ∀ (i : Nat) (xs : List Nat), m ∈ xs →
      (∀ k < 11, checkHBitCols.go k i xs = true) →
      ∃ idx, i ≤ idx ∧ idx < i + xs.length ∧ ∀ k < 11,
        (hBit1 k).testBit idx = m.testBit k ∧ (hBit0 k).testBit idx = !(m.testBit k) := by
    intro i xs
    induction xs generalizing i with
    | nil => intro h; cases h
    | cons y rest ih =>
      intro hmem hcols
      cases hmem with
      | head =>
        refine ⟨i, Nat.le_refl _, by simp, fun k hk => ?_⟩
        have hc := hcols k hk
        simp only [checkHBitCols.go, Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨hc.1.1, hc.1.2⟩
      | tail _ hmem' =>
        have hcols' : ∀ k < 11, checkHBitCols.go k (i + 1) rest = true := by
          intro k hk
          have hc := hcols k hk
          simp only [checkHBitCols.go, Bool.and_eq_true] at hc
          exact hc.2
        obtain ⟨idx, hle, hlt, htb⟩ := ih (i + 1) hmem' hcols'
        exact ⟨idx, by omega, by simp; omega, htb⟩
  have hall : ∀ k < 11, checkHBitCols.go k 0 HList = true := by
    intro k hk
    exact List.all_eq_true.mp cert_H_cols k (List.mem_range.mpr hk)
  obtain ⟨idx, _, hlt, htb⟩ := hgo 0 HList hm hall
  rw [cert_H_len] at hlt
  exact ⟨idx, by omega, htb⟩

private theorem two_pow_121_eq : (2 : Nat) ^ 121 = 2658455991569831745807614120560689152 := by
  have h4 : (2 : Nat) ^ 4 = 16 := rfl
  have h8 : (2 : Nat) ^ 8 = 256 := by rw [show (8 : Nat) = 4 + 4 from rfl, Nat.pow_add, h4]
  have h16 : (2 : Nat) ^ 16 = 65536 := by rw [show (16 : Nat) = 8 + 8 from rfl, Nat.pow_add, h8]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, Nat.pow_add, h16]
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by
    rw [show (64 : Nat) = 32 + 32 from rfl, Nat.pow_add, h32]
  have h96 : (2 : Nat) ^ 96 = 79228162514264337593543950336 := by
    rw [show (96 : Nat) = 64 + 32 from rfl, Nat.pow_add, h64, h32]
  have h112 : (2 : Nat) ^ 112 = 5192296858534827628530496329220096 := by
    rw [show (112 : Nat) = 96 + 16 from rfl, Nat.pow_add, h96, h16]
  have h120 : (2 : Nat) ^ 120 = 1329227995784915872903807060280344576 := by
    rw [show (120 : Nat) = 112 + 8 from rfl, Nat.pow_add, h112, h8]
  rw [show (121 : Nat) = 120 + 1 from rfl, Nat.pow_add, h120, Nat.pow_one]

private theorem hAll_testBit {idx : Nat} (hidx : idx < 121) :
    hAll.testBit idx = true := by
  have h1 : hAll = 2 ^ 121 - 1 := by rw [two_pow_121_eq]; rfl
  rw [h1, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hidx

private theorem hFlowerMask_testBit {a b c idx : Nat} (hidx : idx < 121)
    (hcols : ∀ k < 11, (hBit1 k).testBit idx = c.testBit k ∧ (hBit0 k).testBit idx = !(c.testBit k))
    (hfl : flowerMask a b c = true) :
    (hFlowerMask a b).testBit idx = true := by
  unfold hFlowerMask
  have hfold : ∀ (ks : List Nat) (acc : Nat),
      (∀ k ∈ ks, k < 11) → acc.testBit idx = true →
      (ks.foldl (fun acc k =>
        match a.testBit k, b.testBit k with
        | true, true => acc &&& hBit1 k
        | true, false => acc &&& hBit0 k
        | false, true => acc &&& hBit0 k
        | false, false => acc) acc).testBit idx = true := by
    intro ks
    induction ks with
    | nil => intro acc _ hacc; exact hacc
    | cons k rest ih =>
      intro acc hks hacc
      simp only [List.foldl_cons]
      apply ih _ (fun j hj => hks j (List.Mem.tail _ hj))
      have hk11 : k < 11 := hks k (List.Mem.head _)
      cases ha : a.testBit k <;> cases hb : b.testBit k
      · exact hacc
      · rw [Nat.testBit_and, hacc, (hcols k hk11).2,
            flowerMask_bit_zero_of_ft hfl ha hb]; rfl
      · rw [Nat.testBit_and, hacc, (hcols k hk11).2,
            flowerMask_bit_zero_of_tf hfl ha hb]; rfl
      · rw [Nat.testBit_and, hacc, (hcols k hk11).1,
            flowerMask_bit_one hfl ha hb]; rfl
  exact hfold (List.range 11) hAll (fun k hk => List.mem_range.mp hk) (hAll_testBit hidx)

private theorem checkHSFList_spec {xs : List Nat} (hpw : xs.Pairwise (· < ·))
    (h : checkHSFList xs = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, a < b → hFlowerMask a b = 0 := by
  induction xs with
  | nil => intro a ha; cases ha
  | cons x rest ih =>
    simp only [checkHSFList, Bool.and_eq_true] at h
    have hpw_c := List.pairwise_cons.mp hpw
    intro a ha b hb hab
    cases ha with
    | head =>
      cases hb with
      | head => omega
      | tail _ hb' => exact beq_iff_eq.mp (List.all_eq_true.mp h.1 b hb')
    | tail _ ha' =>
      cases hb with
      | head => have := hpw_c.1 a ha'; omega
      | tail _ hb' => exact ih hpw_c.2 h.2 a ha' b hb' hab

theorem H_strongSF : ∀ a ∈ HList, ∀ b ∈ HList, ∀ c ∈ HList,
    flowerMask a b c = true → a = b ∧ b = c := by
  intro a ha b hb c hc hfl
  have hlt_absurd : ∀ x ∈ HList, ∀ y ∈ HList, x < y → flowerMask x y c = true → False := by
    intro x hx y hy hxy hxyc
    have hz : hFlowerMask x y = 0 := checkHSFList_spec H_pairwise cert_H_sf x hx y hy hxy
    obtain ⟨idx, hidx, hcols⟩ := mem_HList_indexed hc
    have htb := hFlowerMask_testBit hidx hcols hxyc
    rw [hz, Nat.zero_testBit] at htb
    exact Bool.noConfusion htb
  by_cases hab : a = b
  · subst hab
    exact ⟨rfl, H_sperner a ha c hc (flowerMask_self_left hfl)⟩
  · rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact False.elim (hlt_absurd a ha b hb hlt hfl)
    · rw [flowerMask_comm12] at hfl
      exact False.elim (hlt_absurd b hb a ha hgt hfl)

theorem H_inter {a b : Nat} (ha : a ∈ HList) (hb : b ∈ HList) :
    ((a >>> 1) &&& (b >>> 1)) ≠ 0 := by
  have h1 := List.all_eq_true.mp cert_H_inter a ha
  have h2 := List.all_eq_true.mp h1 b hb
  simpa [bne_iff_ne] using h2

/-! ### Exact Port-Count Certificates -/

def hCount (b : Bool) : Nat := if b then 46 else 75

/-- Number of sets of the pure gluing part with port bits `(p, q)`. -/
def totalPortCount (p q : Bool) : Nat :=
  XList.foldl (fun acc x =>
    if (x.testBit 2 == p) && (x.testBit 3 == q) then
      acc + hCount (x.testBit 0) * hCount (x.testBit 1)
    else acc) 0

theorem cert_port_00 : totalPortCount false false = 15916 := by decide +kernel
theorem cert_port_01 : totalPortCount false true  = 26325 := by decide +kernel
theorem cert_port_10 : totalPortCount true  false = 26325 := by decide +kernel
theorem cert_port_11 : totalPortCount true  true  = 36300 := by decide +kernel

end C49aSunflower.CoreMasks
