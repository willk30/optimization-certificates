/-
  Independent semantic & asymptotic-bridge audit of PFRC18 (C18LowerBound.lean).
  Standalone pure Lean 4.36.0 (Init only), zero sorry, zero axioms.
-/
import C18LowerBound

namespace AuditC18

open PFRC18

/-! ## 1. Faithful F_2^n Vector Space Structure -/

theorem nat_lt_pow2 : ∀ k : Nat, k < 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := nat_lt_pow2 k
    rw [Nat.pow_succ]
    omega

theorem audit_vadd_comm {n : Nat} (u v : Vec n) : vadd u v = vadd v u := by
  induction n with
  | zero => cases u; cases v; rfl
  | succ n ih =>
    cases u with | cons a u =>
    cases v with | cons b v =>
    simp [vadd, Bool.xor_comm, ih]

theorem audit_vadd_assoc {n : Nat} (u v w : Vec n) :
    vadd (vadd u v) w = vadd u (vadd v w) := by
  induction n with
  | zero => cases u; cases v; cases w; rfl
  | succ n ih =>
    cases u with | cons a u =>
    cases v with | cons b v =>
    cases w with | cons c w =>
    simp [vadd, ih]

theorem audit_vadd_zero {n : Nat} (u : Vec n) : vadd u (vzero n) = u := by
  induction n with
  | zero => cases u; rfl
  | succ n ih =>
    cases u with | cons a u =>
    simp [vzero, vadd, ih]

theorem audit_vadd_self {n : Nat} (u : Vec n) : vadd u u = vzero n := by
  induction n with
  | zero => cases u; rfl
  | succ n ih =>
    cases u with | cons a u =>
    cases a <;> simp [vzero, vadd, ih]

def vecToFun : {n : Nat} → Vec n → (Fin n → Bool)
  | 0, .nil => Fin.elim0
  | _ + 1, .cons b v => Fin.cases b (vecToFun v)

def funToVec : {n : Nat} → (Fin n → Bool) → Vec n
  | 0, _ => .nil
  | _ + 1, f => .cons (f 0) (funToVec (fun i => f i.succ))

theorem vecToFun_funToVec {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    vecToFun (funToVec f) i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [funToVec, vecToFun]
    | succ j => simp [funToVec, vecToFun, ih]

theorem funToVec_vecToFun {n : Nat} (v : Vec n) : funToVec (vecToFun v) = v := by
  induction n with
  | zero => cases v; rfl
  | succ n ih =>
    cases v with | cons b v =>
    simp only [vecToFun, funToVec]
    exact congrArg (Vec.cons b) (by simpa [Fin.cases_succ] using ih v)

theorem vecToFun_vadd {n : Nat} (u v : Vec n) (i : Fin n) :
    vecToFun (vadd u v) i = xor (vecToFun u i) (vecToFun v i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases u with | cons a u =>
    cases v with | cons b v =>
    cases i using Fin.cases with
    | zero => simp [vadd, vecToFun]
    | succ j => simp [vadd, vecToFun, ih]

/-! ## 2. Faithful Enumeration & Cardinality (`allVecs` and `card`) -/

theorem audit_allVecs_length : ∀ n : Nat, (allVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp [allVecs, List.length_append, List.length_map, audit_allVecs_length n, Nat.pow_succ]
    omega

theorem audit_mem_allVecs : ∀ {n : Nat} (v : Vec n), v ∈ allVecs n
  | 0, .nil => by simp [allVecs]
  | n + 1, .cons b v => by
    have hv := audit_mem_allVecs v
    cases b <;> simp [allVecs, List.mem_append, List.mem_map, hv]

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => .nil
  | a :: xs, .cons hne hnd => by
    refine .cons ?_ (nodup_map_inj hinj hnd)
    intro y hy hEq
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    exact hne z hz (hinj a z hEq)

private theorem pairwise_ne_append {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a xs ih =>
    cases h1 with | cons ha hxs =>
    refine .cons ?_ (ih hxs (fun x hx => hdisj x (List.mem_cons_of_mem a hx)))
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact ha y h
    · exact fun hEq => hdisj a (.head xs) (hEq ▸ h)

theorem audit_allVecs_nodup : ∀ n : Nat, (allVecs n).Nodup
  | 0 => by simp [allVecs]
  | n + 1 => by
    have ih := audit_allVecs_nodup n
    unfold allVecs
    refine pairwise_ne_append ?_ ?_ ?_
    · exact nodup_map_inj (fun x y h => by injection h) ih
    · exact nodup_map_inj (fun x y h => by injection h) ih
    · intro x hx hy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨w, _, h⟩
      cases h

/-! ## 3. Faithful Sumsets, Coset Coverings, and Closedness Characterization -/

theorem audit_sumset_iff {n : Nat} (A : Vec n → Bool) (z : Vec n) :
    sumset A z = true ↔ ∃ x y : Vec n, A x = true ∧ A y = true ∧ vadd x y = z := by
  unfold sumset
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, h⟩
    rcases (Bool.and_eq_true _ _).mp h with ⟨hx, hxz⟩
    refine ⟨x, vadd x z, hx, hxz, ?_⟩
    rw [← audit_vadd_assoc, audit_vadd_self, audit_vadd_comm, audit_vadd_zero]
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨x, audit_mem_allVecs x, ?_⟩
    have heq : vadd x (vadd x y) = y := by
      rw [← audit_vadd_assoc, audit_vadd_self, audit_vadd_comm, audit_vadd_zero]
    rw [heq, hx, hy]
    rfl

theorem audit_coset_iff {n : Nat} (H : Subspace n) (x c : Vec n) :
    H.mem (vadd x c) = true ↔ ∃ h : Vec n, H.mem h = true ∧ x = vadd c h := by
  constructor
  · intro hmem
    refine ⟨vadd x c, hmem, ?_⟩
    rw [audit_vadd_comm x c, ← audit_vadd_assoc, audit_vadd_self, audit_vadd_comm, audit_vadd_zero]
  · rintro ⟨h, hmem, rfl⟩
    have heq : vadd (vadd c h) c = h := by
      rw [audit_vadd_comm (vadd c h) c, ← audit_vadd_assoc, audit_vadd_self, audit_vadd_comm, audit_vadd_zero]
    simpa [heq] using hmem

def subspaceOfAddClosed {n : Nat} (S : Vec n → Bool) (hne : ∃ v0, S v0 = true)
    (hadd : ∀ u v, S u = true → S v = true → S (vadd u v) = true) : Subspace n where
  mem := S
  zero_mem := by
    rcases hne with ⟨v0, hv0⟩
    simpa [audit_vadd_self v0] using hadd v0 v0 hv0 hv0
  add_mem := hadd

/-! ## 4. Full Asymptotic Marton/PFR Lower Bound (C_18 >= 2) -/

theorem pfr_asymptotic_lower_bound (p q C K0 : Nat) (_hq : 0 < q) (hpq : p < 2 * q) :
    ∃ (n : Nat) (A : Vec n → Bool) (K : Nat),
      K0 ≤ K ∧
      0 < card A ∧
      K0 * card A ≤ card (sumset A) ∧
      card (sumset A) ≤ K * card A ∧
      ∀ (H : Subspace n), card H.mem ≤ card A →
        ∀ (T : List (Vec n)),
          (∀ x : Vec n, A x = true → ∃ c ∈ T, H.mem (vadd x c) = true) →
          C * K ^ p < T.length ^ q := by
  let m := K0 + 5 + C * 256 ^ q
  have hm : 5 ≤ m := by omega
  rcases c18_quadratic_lower_bound m hm with ⟨n, A, hA_pos, hdoub_lb, hdoub_ub, hcov_lb⟩
  refine ⟨n, A, 8 * 2 ^ m, ?_, hA_pos, ?_, hdoub_ub, ?_⟩
  · have hk0_lt : K0 < 2 ^ m := Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt (nat_lt_pow2 m))
    have hk0_le_pow : K0 ≤ 2 ^ m := Nat.le_of_lt hk0_lt
    have hpow_le : 2 ^ m ≤ 8 * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.le_trans hk0_le_pow hpow_le
  · have hk0_le_m2 : K0 ≤ m - 2 := by omega
    have hk0_le_pow : K0 ≤ 2 ^ (m - 2) :=
      Nat.le_trans hk0_le_m2 (Nat.le_of_lt (nat_lt_pow2 (m - 2)))
    exact Nat.le_trans (Nat.mul_le_mul_right (card A) hk0_le_pow) hdoub_lb
  · intro H hHA T hcov
    have hT := (hcov_lb H hHA T hcov).2
    have hpow_q : ((8 * 2 ^ m) ^ 2) ^ q ≤ (256 * T.length) ^ q :=
      Nat.pow_le_pow_left hT q
    have hK_eq : ((8 * 2 ^ m) ^ 2) ^ q = (8 * 2 ^ m) ^ (2 * q) :=
      (Nat.pow_mul (8 * 2 ^ m) 2 q).symm
    have hR_eq : (256 * T.length) ^ q = 256 ^ q * T.length ^ q :=
      Nat.mul_pow 256 T.length q
    rw [hK_eq, hR_eq] at hpow_q
    have hK_pos : 0 < 8 * 2 ^ m := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hm_lt : C * 256 ^ q < 2 ^ m :=
      Nat.lt_of_lt_of_le (by omega) (Nat.le_of_lt (nat_lt_pow2 m))
    have hC_lt_K : C * 256 ^ q < 8 * 2 ^ m :=
      Nat.lt_of_lt_of_le hm_lt (Nat.le_mul_of_pos_left _ (by omega))
    have hKp_pos : 0 < (8 * 2 ^ m) ^ p := Nat.pow_pos hK_pos
    have hstep1 : (C * 256 ^ q) * (8 * 2 ^ m) ^ p < (8 * 2 ^ m) * (8 * 2 ^ m) ^ p :=
      Nat.mul_lt_mul_of_pos_right hC_lt_K hKp_pos
    have hstep2 : (8 * 2 ^ m) * (8 * 2 ^ m) ^ p = (8 * 2 ^ m) ^ (p + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hstep3 : (8 * 2 ^ m) ^ (p + 1) ≤ (8 * 2 ^ m) ^ (2 * q) :=
      Nat.pow_le_pow_right hK_pos hpq
    have hlt_all : 256 ^ q * (C * (8 * 2 ^ m) ^ p) < 256 ^ q * T.length ^ q := by
      have hassoc : 256 ^ q * (C * (8 * 2 ^ m) ^ p) = (C * 256 ^ q) * (8 * 2 ^ m) ^ p := by ac_rfl
      rw [hassoc]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hstep1 (by rw [hstep2]; exact hstep3)) hpow_q
    exact Nat.lt_of_mul_lt_mul_left hlt_all

#print axioms pfr_asymptotic_lower_bound

end AuditC18
