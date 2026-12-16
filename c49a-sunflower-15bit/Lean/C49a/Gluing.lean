module

public import C49a.Defs

/-!
# DEGKM Opposite-Port Gluing and Inductive Chain Construction

This module formalizes from first principles:
1. Generic Sperner (antichain) and strong `3`-sunflower-free (`IsStrongSF`) set families on any
   finite ground type `α`, and their transport along equivalences `α ≃ β`.
2. Basic properties of `maxSunflowerFree`: lower bound from any `3`-sunflower-free family,
   trivial upper bound `maxSunflowerFree n ≤ 2 ^ n`, and monotonicity `m ≤ n → f(m) ≤ f(n)`.
3. The exact Deuber-Erdős-Gunderson-Kostochka-Meyer (DEGKM) opposite-port gluing theorem:
   gluing two Sperner `3`-sunflower-free families along opposite bits at a joined port and erasing
   the joined port produces a Sperner `3`-sunflower-free family with exact product port counts.
4. Inductive chaining of `k + 1` copies of an `(m + 2)`-point `2`-port block on `m * (k + 1) + 2`
   points, giving exact `2 × 2` transfer-matrix counts `v (k + 1) = M * v k`.
-/

@[expose] public section

namespace C49aSunflower.Gluing

/-- Three sets have equal pairwise intersections. -/
def IsInterEq {α : Type*} [DecidableEq α] (A B C : Finset α) : Prop :=
  A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C

/-- A family `F` of subsets of `α` is Sperner (an antichain under `⊆`). -/
def IsSperner {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B

/-- A family `F` is strongly `3`-sunflower-free if every intersection-equal triple in `F` is
constant (`A = B = C`). -/
def IsStrongSF {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, IsInterEq A B C → A = B ∧ B = C

/-- Generic `3`-sunflower-freeness on any ground type `α`. -/
def IsThreeSFGen {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
    ¬ (A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C)

theorem isStrongSF_imp_isThreeSFGen {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (h : IsStrongSF F) : IsThreeSFGen F := by
  intro A hA B hB C hC ⟨hAB, _, _, h1, h2⟩
  exact hAB (h A hA B hB C hC ⟨h1, h2⟩).1

theorem isThreeSFGen_iff_isThreeSunflowerFree {n : ℕ} {F : Finset (Finset (Fin n))} :
    IsThreeSFGen F ↔ IsThreeSunflowerFree F := Iff.rfl

/-- Transport a family along an equivalence `e : α ≃ β`. -/
def mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (F : Finset (Finset α)) : Finset (Finset β) :=
  F.image (fun S => S.map e.toEmbedding)

theorem mapFamily_card {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (F : Finset (Finset α)) : (mapFamily e F).card = F.card := by
  apply Finset.card_image_of_injective
  intro A B hAB
  ext x
  have hx := Finset.ext_iff.mp hAB (e x)
  simpa using hx

theorem mapFamily_isSperner {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {F : Finset (Finset α)} (h : IsSperner F) : IsSperner (mapFamily e F) := by
  intro A' hA' B' hB' hsub
  rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
  rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
  have hAB : A ⊆ B := by
    intro x hx
    have : e x ∈ B.map e.toEmbedding := hsub (Finset.mem_map_of_mem _ hx)
    simpa using this
  rw [h A hA B hB hAB]

theorem mapFamily_isStrongSF {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    {F : Finset (Finset α)} (h : IsStrongSF F) : IsStrongSF (mapFamily e F) := by
  intro A' hA' B' hB' C' hC' ⟨h1, h2⟩
  rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
  rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
  rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
  have heq : IsInterEq A B C := by
    constructor <;> ext x
    · have hx := Finset.ext_iff.mp h1 (e x)
      simpa [Finset.mem_inter] using hx
    · have hx := Finset.ext_iff.mp h2 (e x)
      simpa [Finset.mem_inter] using hx
  obtain ⟨rfl, rfl⟩ := h A hA B hB C hC heq
  exact ⟨rfl, rfl⟩

/-- Bound `maxSunflowerFree n` below by the cardinality of any `3`-sunflower-free family. -/
theorem card_le_maxSunflowerFree {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsThreeSunflowerFree F) : F.card ≤ maxSunflowerFree n := by
  unfold maxSunflowerFree
  apply le_csSup
  · refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
    rintro k ⟨G, _, rfl⟩
    exact Finset.card_le_univ G
  · exact ⟨F, hF, rfl⟩

/-- Bound `maxSunflowerFree n` below using any strongly `3`-sunflower-free family on an `n`-element
type `α`. -/
theorem card_le_maxSunflowerFree_of_equiv {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hcard : Fintype.card α = n) {F : Finset (Finset α)} (hF : IsStrongSF F) :
    F.card ≤ maxSunflowerFree n := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  have hsf : IsThreeSunflowerFree (mapFamily e F) :=
    isStrongSF_imp_isThreeSFGen (mapFamily_isStrongSF e hF)
  have hle := card_le_maxSunflowerFree hsf
  rwa [mapFamily_card] at hle

/-- Trivial upper bound `maxSunflowerFree n ≤ 2 ^ n`. -/
theorem maxSunflowerFree_le_two_pow (n : ℕ) : maxSunflowerFree n ≤ 2 ^ n := by
  unfold maxSunflowerFree
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro A hA
    exact absurd hA (Finset.notMem_empty A)
  · rintro k ⟨F, _, rfl⟩
    calc F.card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ F
      _ = 2 ^ n := by simp

/-- Monotonicity: `m ≤ n → maxSunflowerFree m ≤ maxSunflowerFree n`. -/
theorem maxSunflowerFree_mono {m n : ℕ} (hmn : m ≤ n) :
    maxSunflowerFree m ≤ maxSunflowerFree n := by
  unfold maxSunflowerFree
  apply csSup_le
  · refine ⟨0, ∅, ?_, rfl⟩
    intro A hA
    exact absurd hA (Finset.notMem_empty A)
  · rintro k ⟨F, hF, rfl⟩
    let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
    let G : Finset (Finset (Fin n)) := F.image (fun S => S.map emb)
    have hG_card : G.card = F.card := by
      apply Finset.card_image_of_injective
      intro A B hAB
      ext x
      have hx := Finset.ext_iff.mp hAB (emb x)
      simpa using hx
    have hG_sf : IsThreeSunflowerFree G := by
      intro A' hA' B' hB' C' hC' ⟨hAB, hAC, hBC, h1, h2⟩
      rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
      rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
      apply hF A hA B hB C hC
      refine ⟨fun h => hAB (congrArg _ h), fun h => hAC (congrArg _ h),
              fun h => hBC (congrArg _ h), ?_, ?_⟩
      · ext x
        have hx := Finset.ext_iff.mp h1 (emb x)
        simpa [Finset.mem_inter] using hx
      · ext x
        have hx := Finset.ext_iff.mp h2 (emb x)
        simpa [Finset.mem_inter] using hx
    have hle : G.card ≤ maxSunflowerFree n := card_le_maxSunflowerFree hG_sf
    simpa [maxSunflowerFree, hG_card] using hle

/-! ### DEGKM Opposite-Port Gluing on `Option α` and `Option β` -/

/-- Erase the distinguished port `none` from `A : Finset (Option α)`, yielding a subset of `α`. -/
def erasePort {α : Type*} [DecidableEq α] (A : Finset (Option α)) : Finset α :=
  A.biUnion Option.toFinset

@[simp]
theorem mem_erasePort {α : Type*} [DecidableEq α] {A : Finset (Option α)} {x : α} :
    x ∈ erasePort A ↔ some x ∈ A := by
  simp [erasePort]

theorem erasePort_inter {α : Type*} [DecidableEq α] (A B : Finset (Option α)) :
    erasePort (A ∩ B) = erasePort A ∩ erasePort B := by
  ext x
  simp

/-- Project `(A, B)` to `α ⊕ β` by erasing the joined `none` port on both sides and taking the
disjoint sum. -/
def glueSet {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset (Option α)) (B : Finset (Option β)) : Finset (α ⊕ β) :=
  (erasePort A).disjSum (erasePort B)

theorem mem_glueSet_inl {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset (Option α)} {B : Finset (Option β)} {x : α} :
    Sum.inl x ∈ glueSet A B ↔ some x ∈ A := by
  simp [glueSet]

theorem mem_glueSet_inr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset (Option α)} {B : Finset (Option β)} {y : β} :
    Sum.inr y ∈ glueSet A B ↔ some y ∈ B := by
  simp [glueSet]

/-- Compatible pairs `(A, B) ∈ F × G` whose `none` port bits are strictly opposite. -/
def compatPairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset (Option α))) (G : Finset (Finset (Option β))) :
    Finset (Finset (Option α) × Finset (Option β)) :=
  (F ×ˢ G).filter (fun p => decide (none ∈ p.1) != decide (none ∈ p.2))

/-- The DEGKM opposite-port glued family on `α ⊕ β`. -/
def glueFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset (Finset (Option α))) (G : Finset (Finset (Option β))) :
    Finset (Finset (α ⊕ β)) :=
  (compatPairs F G).image (fun p => glueSet p.1 p.2)

private theorem subset_option_of_erasePort {γ : Type*} [DecidableEq γ]
    {X Y : Finset (Option γ)}
    (hE : erasePort X ⊆ erasePort Y) (hN : none ∈ X → none ∈ Y) : X ⊆ Y := by
  intro z hz
  cases z with
  | none => exact hN hz
  | some x => exact mem_erasePort.mp (hE (mem_erasePort.mpr hz))

/-- Key DEGKM lemma: if `F` and `G` are Sperner, then containment of two opposite-port glued sets
forces equality of BOTH preimage sets `(A₁, B₁) = (A₂, B₂)`. -/
theorem glueSet_subset_imp_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset (Finset (Option α))} {G : Finset (Finset (Option β))}
    (hF : IsSperner F) (hG : IsSperner G)
    {p₁ p₂ : Finset (Option α) × Finset (Option β)}
    (hp₁ : p₁ ∈ compatPairs F G) (hp₂ : p₂ ∈ compatPairs F G)
    (hsub : glueSet p₁.1 p₁.2 ⊆ glueSet p₂.1 p₂.2) :
    p₁ = p₂ := by
  rcases p₁ with ⟨A₁, B₁⟩
  rcases p₂ with ⟨A₂, B₂⟩
  simp only [compatPairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  obtain ⟨⟨hA₁, hB₁⟩, hopp₁⟩ := hp₁
  obtain ⟨⟨hA₂, hB₂⟩, hopp₂⟩ := hp₂
  have hEA : erasePort A₁ ⊆ erasePort A₂ := by
    intro x hx
    have := hsub (mem_glueSet_inl.mpr (mem_erasePort.mp hx))
    exact mem_erasePort.mpr (mem_glueSet_inl.mp this)
  have hEB : erasePort B₁ ⊆ erasePort B₂ := by
    intro y hy
    have := hsub (mem_glueSet_inr.mpr (mem_erasePort.mp hy))
    exact mem_erasePort.mpr (mem_glueSet_inr.mp this)
  by_cases ha₁ : none ∈ A₁ <;> by_cases ha₂ : none ∈ A₂
  · have hAeq : A₁ = A₂ := hF A₁ hA₁ A₂ hA₂ (subset_option_of_erasePort hEA (fun _ => ha₂))
    have hb₁ : none ∉ B₁ := by simpa [ha₁] using hopp₁
    have hb₂ : none ∉ B₂ := by simpa [ha₂] using hopp₂
    have hBeq : B₁ = B₂ := hG B₁ hB₁ B₂ hB₂ (subset_option_of_erasePort hEB (fun h => absurd h hb₁))
    exact Prod.ext hAeq hBeq
  · have hb₁ : none ∉ B₁ := by simpa [ha₁] using hopp₁
    have hb₂ : none ∈ B₂ := by simpa [ha₂] using hopp₂
    have hBeq : B₁ = B₂ := hG B₁ hB₁ B₂ hB₂ (subset_option_of_erasePort hEB (fun h => absurd h hb₁))
    exact absurd (hBeq ▸ hb₂) hb₁
  · have hAeq : A₁ = A₂ := hF A₁ hA₁ A₂ hA₂ (subset_option_of_erasePort hEA (fun h => absurd h ha₁))
    exact absurd (hAeq ▸ ha₂) ha₁
  · have hAeq : A₁ = A₂ := hF A₁ hA₁ A₂ hA₂ (subset_option_of_erasePort hEA (fun h => absurd h ha₁))
    have hb₁ : none ∈ B₁ := by simpa [ha₁] using hopp₁
    have hb₂ : none ∈ B₂ := by simpa [ha₂] using hopp₂
    have hBeq : B₁ = B₂ := hG B₁ hB₁ B₂ hB₂ (subset_option_of_erasePort hEB (fun _ => hb₂))
    exact Prod.ext hAeq hBeq

theorem glueSet_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset (Finset (Option α))} {G : Finset (Finset (Option β))}
    (hF : IsSperner F) (hG : IsSperner G) :
    Set.InjOn (fun p : Finset (Option α) × Finset (Option β) => glueSet p.1 p.2)
      (compatPairs F G : Set _) := by
  intro p₁ hp₁ p₂ hp₂ heq
  dsimp only at heq
  exact glueSet_subset_imp_eq hF hG hp₁ hp₂ (by rw [heq])

theorem glueFamily_isSperner {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset (Finset (Option α))} {G : Finset (Finset (Option β))}
    (hF : IsSperner F) (hG : IsSperner G) :
    IsSperner (glueFamily F G) := by
  intro S₁ hS₁ S₂ hS₂ hsub
  rcases Finset.mem_image.mp hS₁ with ⟨p₁, hp₁, rfl⟩
  rcases Finset.mem_image.mp hS₂ with ⟨p₂, hp₂, rfl⟩
  rw [glueSet_subset_imp_eq hF hG hp₁ hp₂ hsub]

/-- Boolean case-split lemma for DEGKM opposite ports: for any three booleans `a₁, a₂, a₃`,
either `(a₁, a₂, a₃)` or `(!a₁, !a₂, !a₃)` has all three pairwise conjunctions equal. -/
private theorem bool_opp_interEq (a₁ a₂ a₃ : Bool) :
    ((a₁ && a₂) = (a₁ && a₃) ∧ (a₁ && a₂) = (a₂ && a₃)) ∨
    (((!a₁) && (!a₂)) = ((!a₁) && (!a₃)) ∧ ((!a₁) && (!a₂)) = ((!a₂) && (!a₃))) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> decide

private theorem isInterEq_option_of_erasePort {γ : Type*} [DecidableEq γ]
    {X₁ X₂ X₃ : Finset (Option γ)}
    (hE : IsInterEq (erasePort X₁) (erasePort X₂) (erasePort X₃))
    (hN : (decide (none ∈ X₁) && decide (none ∈ X₂)) =
          (decide (none ∈ X₁) && decide (none ∈ X₃)) ∧
          (decide (none ∈ X₁) && decide (none ∈ X₂)) =
          (decide (none ∈ X₂) && decide (none ∈ X₃))) :
    IsInterEq X₁ X₂ X₃ := by
  constructor <;> ext z <;> cases z with
  | none =>
    simp only [Finset.mem_inter]
    have h1 := hN.1
    have h2 := hN.2
    by_cases hX₁ : none ∈ X₁ <;> by_cases hX₂ : none ∈ X₂ <;> by_cases hX₃ : none ∈ X₃ <;>
      simp_all
  | some x =>
    have h1 := Finset.ext_iff.mp hE.1 x
    have h2 := Finset.ext_iff.mp hE.2 x
    simp only [Finset.mem_inter, mem_erasePort] at h1 h2 ⊢
    first | exact h1 | exact h2

/-- Exact DEGKM Opposite-Port Gluing Theorem: gluing two strongly `3`-sunflower-free families
along opposite ports produces a strongly `3`-sunflower-free family. -/
theorem glueFamily_isStrongSF {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset (Finset (Option α))} {G : Finset (Finset (Option β))}
    (hF : IsStrongSF F) (hG : IsStrongSF G) :
    IsStrongSF (glueFamily F G) := by
  intro S₁ hS₁ S₂ hS₂ S₃ hS₃ hIE
  rcases Finset.mem_image.mp hS₁ with ⟨⟨A₁, B₁⟩, hp₁, rfl⟩
  rcases Finset.mem_image.mp hS₂ with ⟨⟨A₂, B₂⟩, hp₂, rfl⟩
  rcases Finset.mem_image.mp hS₃ with ⟨⟨A₃, B₃⟩, hp₃, rfl⟩
  simp only [compatPairs, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂ hp₃
  obtain ⟨⟨hA₁, hB₁⟩, hopp₁⟩ := hp₁
  obtain ⟨⟨hA₂, hB₂⟩, hopp₂⟩ := hp₂
  obtain ⟨⟨hA₃, hB₃⟩, hopp₃⟩ := hp₃
  have hEA : IsInterEq (erasePort A₁) (erasePort A₂) (erasePort A₃) := by
    constructor <;> ext x
    · have hx := Finset.ext_iff.mp hIE.1 (Sum.inl x)
      simpa [Finset.mem_inter, mem_glueSet_inl, mem_erasePort] using hx
    · have hx := Finset.ext_iff.mp hIE.2 (Sum.inl x)
      simpa [Finset.mem_inter, mem_glueSet_inl, mem_erasePort] using hx
  have hEB : IsInterEq (erasePort B₁) (erasePort B₂) (erasePort B₃) := by
    constructor <;> ext y
    · have hy := Finset.ext_iff.mp hIE.1 (Sum.inr y)
      simpa [Finset.mem_inter, mem_glueSet_inr, mem_erasePort] using hy
    · have hy := Finset.ext_iff.mp hIE.2 (Sum.inr y)
      simpa [Finset.mem_inter, mem_glueSet_inr, mem_erasePort] using hy
  have hb₁ : decide (none ∈ B₁) = !decide (none ∈ A₁) := by
    cases h : decide (none ∈ A₁) <;> cases h' : decide (none ∈ B₁) <;> simp_all
  have hb₂ : decide (none ∈ B₂) = !decide (none ∈ A₂) := by
    cases h : decide (none ∈ A₂) <;> cases h' : decide (none ∈ B₂) <;> simp_all
  have hb₃ : decide (none ∈ B₃) = !decide (none ∈ A₃) := by
    cases h : decide (none ∈ A₃) <;> cases h' : decide (none ∈ B₃) <;> simp_all
  rcases bool_opp_interEq (decide (none ∈ A₁)) (decide (none ∈ A₂)) (decide (none ∈ A₃)) with
    hA_bool | hB_bool
  · have hA_ie : IsInterEq A₁ A₂ A₃ := isInterEq_option_of_erasePort hEA hA_bool
    obtain ⟨rfl, rfl⟩ := hF A₁ hA₁ A₂ hA₂ A₃ hA₃ hA_ie
    have hB_eq_bool : decide (none ∈ B₁) = decide (none ∈ B₂) ∧
        decide (none ∈ B₂) = decide (none ∈ B₃) := by
      rw [hb₁, hb₂, hb₃]; exact ⟨rfl, rfl⟩
    have hB_ie : IsInterEq B₁ B₂ B₃ := isInterEq_option_of_erasePort hEB (by
      rw [hB_eq_bool.1, hB_eq_bool.2]; exact ⟨rfl, rfl⟩)
    obtain ⟨rfl, rfl⟩ := hG B₁ hB₁ B₂ hB₂ B₃ hB₃ hB_ie
    exact ⟨rfl, rfl⟩
  · rw [← hb₁, ← hb₂, ← hb₃] at hB_bool
    have hB_ie : IsInterEq B₁ B₂ B₃ := isInterEq_option_of_erasePort hEB hB_bool
    obtain ⟨rfl, rfl⟩ := hG B₁ hB₁ B₂ hB₂ B₃ hB₃ hB_ie
    have ha_eq : decide (none ∈ A₁) = decide (none ∈ A₂) ∧
        decide (none ∈ A₂) = decide (none ∈ A₃) := by
      have h12 : (!decide (none ∈ A₁)) = (!decide (none ∈ A₂)) := hb₁.symm.trans hb₂
      have h23 : (!decide (none ∈ A₂)) = (!decide (none ∈ A₃)) := hb₂.symm.trans hb₃
      exact ⟨Bool.not_inj h12, Bool.not_inj h23⟩
    have hA_ie : IsInterEq A₁ A₂ A₃ := isInterEq_option_of_erasePort hEA (by
      rw [ha_eq.1, ha_eq.2]; exact ⟨rfl, rfl⟩)
    obtain ⟨rfl, rfl⟩ := hF A₁ hA₁ A₂ hA₂ A₃ hA₃ hA_ie
    exact ⟨rfl, rfl⟩

/-! ### Exact Port Counting Under Opposite-Port Gluing -/

/-- Exact count of members of `glueFamily F G` satisfying a predicate `P` on the left half
(`some x ∈ A`, i.e., `Sum.inl x ∈ glueSet A B`). -/
theorem glueFamily_filter_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : Finset (Finset (Option α))} {G : Finset (Finset (Option β))}
    (hF : IsSperner F) (hG : IsSperner G) (x : α) (b : Bool) :
    ((glueFamily F G).filter (fun S => decide (Sum.inl x ∈ S) == b)).card =
      (F.filter (fun A => decide (some x ∈ A) == b && decide (none ∈ A) == true)).card *
        (G.filter (fun B => decide (none ∈ B) == false)).card +
      (F.filter (fun A => decide (some x ∈ A) == b && decide (none ∈ A) == false)).card *
        (G.filter (fun B => decide (none ∈ B) == true)).card := by
  let P_all := (compatPairs F G).filter (fun p => decide (some x ∈ p.1) == b)
  have himg : (glueFamily F G).filter (fun S => decide (Sum.inl x ∈ S) == b) =
      P_all.image (fun p => glueSet p.1 p.2) := by
    ext S
    simp only [glueFamily, Finset.mem_filter, Finset.mem_image, P_all]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hpb⟩
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      simpa [mem_glueSet_inl] using hpb
    · rintro ⟨p, ⟨hp, hpb⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      simpa [mem_glueSet_inl] using hpb
  rw [himg]
  have hinj : Set.InjOn (fun p : Finset (Option α) × Finset (Option β) => glueSet p.1 p.2)
      (P_all : Set _) :=
    (glueSet_injOn hF hG).mono (fun p hp => (Finset.mem_filter.mp hp).1)
  rw [Finset.card_image_of_injOn hinj]
  let P1 := (F.filter (fun A => decide (some x ∈ A) == b && decide (none ∈ A) == true)) ×ˢ
            (G.filter (fun B => decide (none ∈ B) == false))
  let P0 := (F.filter (fun A => decide (some x ∈ A) == b && decide (none ∈ A) == false)) ×ˢ
            (G.filter (fun B => decide (none ∈ B) == true))
  have hdisj : Disjoint P1 P0 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp0
    simp only [P1, P0, Finset.mem_product, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq] at hp1 hp0
    exact Bool.false_ne_true (hp0.1.2.2.symm.trans hp1.1.2.2)
  have hunion : P_all = P1 ∪ P0 := by
    ext ⟨A, B⟩
    simp only [P_all, P1, P0, compatPairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Bool.and_eq_true, beq_iff_eq]
    by_cases ha : none ∈ A <;> by_cases hb : none ∈ B <;>
      by_cases hx : (decide (some x ∈ A) = b) <;> simp [ha, hb, hx]
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]

/-! ### Inductive Chain of `k + 1` Copies of a `2`-Port Block -/

/-- Pull a distinguished point `p : γ` out to `none : Option {z : γ // z ≠ p}`. -/
def splitPortEquiv {γ : Type*} [DecidableEq γ] (p : γ) :
    γ ≃ Option {z : γ // z ≠ p} where
  toFun z := if h : z = p then none else some ⟨z, h⟩
  invFun
    | none => p
    | some z => z.1
  left_inv z := by
    by_cases h : z = p <;> simp [h]
  right_inv o := by
    cases o with
    | none => simp
    | some z => simp [z.2]

/-- A `2`-port Sperner strongly `3`-sunflower-free block on an `(m + 2)`-point finite type `β`. -/
structure TwoPortBlock (β : Type*) [Fintype β] [DecidableEq β] where
  family : Finset (Finset β)
  lp : β
  rp : β
  lp_ne_rp : lp ≠ rp
  sperner : IsSperner family
  strongSF : IsStrongSF family

/-- Port count `N_{p,q}` of a `2`-port block. -/
def TwoPortBlock.portCount {β : Type*} [Fintype β] [DecidableEq β]
    (B : TwoPortBlock β) (p q : Bool) : ℕ :=
  (B.family.filter (fun S => decide (B.lp ∈ S) == p && decide (B.rp ∈ S) == q)).card

theorem TwoPortBlock.row_sum {β : Type*} [Fintype β] [DecidableEq β]
    (B : TwoPortBlock β) (p : Bool) :
    B.portCount p false + B.portCount p true =
      (B.family.filter (fun S => decide (B.lp ∈ S) == p)).card := by
  rw [Nat.add_comm]
  simpa [TwoPortBlock.portCount, Finset.filter_filter] using
    (Finset.card_filter_add_card_filter_not
      (s := B.family.filter (fun S => decide (B.lp ∈ S) == p)) (fun S => B.rp ∈ S))

theorem card_split_port {β : Type*} [DecidableEq β] (F : Finset (Finset β)) (lp : β) :
    (F.filter (fun S => decide (lp ∈ S) == false)).card +
      (F.filter (fun S => decide (lp ∈ S) == true)).card = F.card := by
  rw [Nat.add_comm]
  simpa using (Finset.card_filter_add_card_filter_not (s := F) (fun S => lp ∈ S))

/-- Recurrence `(v0 k, v1 k)` for the left-port `0` and `1` counts of a `k + 1`-block chain. -/
def chainVec {β : Type*} [Fintype β] [DecidableEq β] (B : TwoPortBlock β) : ℕ → ℕ × ℕ
  | 0 => (B.portCount false false + B.portCount false true,
          B.portCount true false + B.portCount true true)
  | k + 1 =>
    let v := chainVec B k
    (B.portCount false true * v.1 + B.portCount false false * v.2,
     B.portCount true true * v.1 + B.portCount true false * v.2)

private theorem filter_card_mapFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Finset α)) (p : α) (b : Bool) :
    ((mapFamily e F).filter (fun S => decide (e p ∈ S) == b)).card =
      (F.filter (fun A => decide (p ∈ A) == b)).card := by
  have himg : (mapFamily e F).filter (fun S => decide (e p ∈ S) == b) =
      mapFamily e (F.filter (fun A => decide (p ∈ A) == b)) := by
    ext S
    simp only [mapFamily, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hb⟩
      refine ⟨A, ⟨hA, ?_⟩, rfl⟩
      simpa using hb
    · rintro ⟨A, ⟨hA, hb⟩, rfl⟩
      refine ⟨⟨A, hA, rfl⟩, ?_⟩
      simpa using hb
  rw [himg, mapFamily_card]

private theorem filter_card_mapFamily_two {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (F : Finset (Finset α)) (p q : α) (bp bq : Bool) :
    ((mapFamily e F).filter (fun S => decide (e p ∈ S) == bp && decide (e q ∈ S) == bq)).card =
      (F.filter (fun A => decide (p ∈ A) == bp && decide (q ∈ A) == bq)).card := by
  have himg : (mapFamily e F).filter (fun S => decide (e p ∈ S) == bp && decide (e q ∈ S) == bq) =
      mapFamily e (F.filter (fun A => decide (p ∈ A) == bp && decide (q ∈ A) == bq)) := by
    ext S
    simp only [mapFamily, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hb⟩
      refine ⟨A, ⟨hA, ?_⟩, rfl⟩
      simpa using hb
    · rintro ⟨A, ⟨hA, hb⟩, rfl⟩
      refine ⟨⟨A, hA, rfl⟩, ?_⟩
      simpa using hb
  rw [himg, mapFamily_card]

/-- Inductive opposite-port chain theorem: for every `k : ℕ`, gluing `k + 1` copies of a
`(m + 2)`-point `2`-port Sperner strongly `3`-sunflower-free block `B` produces a Sperner
strongly `3`-sunflower-free family on `Fin (m * (k + 1) + 2)` with exact transfer-matrix counts
`chainVec B k`. -/
theorem exists_chain_family {β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}
    (B : TwoPortBlock β) (hcard : Fintype.card β = m + 2) :
    ∀ k : ℕ, ∃ (F : Finset (Finset (Fin (m * (k + 1) + 2)))) (lp : Fin (m * (k + 1) + 2)),
      IsSperner F ∧ IsStrongSF F ∧
      (F.filter (fun S => decide (lp ∈ S) == false)).card = (chainVec B k).1 ∧
      (F.filter (fun S => decide (lp ∈ S) == true)).card = (chainVec B k).2 := by
  intro k
  induction k with
  | zero =>
    have hc0 : Fintype.card β = m * (0 + 1) + 2 := by simpa using hcard
    let e : β ≃ Fin (m * (0 + 1) + 2) := Fintype.equivFinOfCardEq hc0
    refine ⟨mapFamily e B.family, e B.lp, mapFamily_isSperner e B.sperner,
      mapFamily_isStrongSF e B.strongSF, ?_, ?_⟩
    · rw [filter_card_mapFamily, chainVec, B.row_sum false]
    · rw [filter_card_mapFamily, chainVec, B.row_sum true]
  | succ k ih =>
    rcases ih with ⟨Fk, lpk, hFk_sp, hFk_sf, hFk_v0, hFk_v1⟩
    let eB : β ≃ Option {z : β // z ≠ B.rp} := splitPortEquiv B.rp
    let eK : Fin (m * (k + 1) + 2) ≃ Option {w : Fin (m * (k + 1) + 2) // w ≠ lpk} :=
      splitPortEquiv lpk
    let FB := mapFamily eB B.family
    let FG := mapFamily eK Fk
    let G := glueFamily FB FG
    have hcard_sum :
        Fintype.card ({z : β // z ≠ B.rp} ⊕ {w : Fin (m * (k + 1) + 2) // w ≠ lpk}) =
          m * (k + 1 + 1) + 2 := by
      rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_compl]
      simp only [Fintype.card_unique, Fintype.card_fin, hcard]
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub2 : m * (k + 1) + 2 - 1 = m * (k + 1) + 1 := by omega
      rw [hsub1, hsub2]
      ring
    let eOut := Fintype.equivFinOfCardEq hcard_sum
    let lpSub : {z : β // z ≠ B.rp} := ⟨B.lp, B.lp_ne_rp⟩
    have heB_lp : eB B.lp = some lpSub := by simp [eB, splitPortEquiv, B.lp_ne_rp, lpSub]
    have heB_rp : eB B.rp = none := by simp [eB, splitPortEquiv]
    have heK_lp : eK lpk = none := by simp [eK, splitPortEquiv]
    have hFB_sp : IsSperner FB := mapFamily_isSperner eB B.sperner
    have hFG_sp : IsSperner FG := mapFamily_isSperner eK hFk_sp
    have hFB_sf : IsStrongSF FB := mapFamily_isStrongSF eB B.strongSF
    have hFG_sf : IsStrongSF FG := mapFamily_isStrongSF eK hFk_sf
    have hG_sp : IsSperner G := glueFamily_isSperner hFB_sp hFG_sp
    have hG_sf : IsStrongSF G := glueFamily_isStrongSF hFB_sf hFG_sf
    refine ⟨mapFamily eOut G, eOut (Sum.inl lpSub), mapFamily_isSperner eOut hG_sp,
      mapFamily_isStrongSF eOut hG_sf, ?_, ?_⟩
    · rw [filter_card_mapFamily, glueFamily_filter_card hFB_sp hFG_sp lpSub false]
      simp only [chainVec, TwoPortBlock.portCount]
      have h1 : (FB.filter (fun A => decide (some lpSub ∈ A) == false && decide (none ∈ A) == true)).card =
          (B.family.filter (fun A => decide (B.lp ∈ A) == false && decide (B.rp ∈ A) == true)).card := by
        rw [← heB_lp, ← heB_rp]; exact filter_card_mapFamily_two eB B.family B.lp B.rp false true
      have h2 : (FB.filter (fun A => decide (some lpSub ∈ A) == false && decide (none ∈ A) == false)).card =
          (B.family.filter (fun A => decide (B.lp ∈ A) == false && decide (B.rp ∈ A) == false)).card := by
        rw [← heB_lp, ← heB_rp]; exact filter_card_mapFamily_two eB B.family B.lp B.rp false false
      have h3 : (FG.filter (fun S => decide (none ∈ S) == false)).card = (chainVec B k).1 := by
        rw [← heK_lp, filter_card_mapFamily]; exact hFk_v0
      have h4 : (FG.filter (fun S => decide (none ∈ S) == true)).card = (chainVec B k).2 := by
        rw [← heK_lp, filter_card_mapFamily]; exact hFk_v1
      rw [h1, h2, h3, h4]
    · rw [filter_card_mapFamily, glueFamily_filter_card hFB_sp hFG_sp lpSub true]
      simp only [chainVec, TwoPortBlock.portCount]
      have h1 : (FB.filter (fun A => decide (some lpSub ∈ A) == true && decide (none ∈ A) == true)).card =
          (B.family.filter (fun A => decide (B.lp ∈ A) == true && decide (B.rp ∈ A) == true)).card := by
        rw [← heB_lp, ← heB_rp]; exact filter_card_mapFamily_two eB B.family B.lp B.rp true true
      have h2 : (FB.filter (fun A => decide (some lpSub ∈ A) == true && decide (none ∈ A) == false)).card =
          (B.family.filter (fun A => decide (B.lp ∈ A) == true && decide (B.rp ∈ A) == false)).card := by
        rw [← heB_lp, ← heB_rp]; exact filter_card_mapFamily_two eB B.family B.lp B.rp true false
      have h3 : (FG.filter (fun S => decide (none ∈ S) == false)).card = (chainVec B k).1 := by
        rw [← heK_lp, filter_card_mapFamily]; exact hFk_v0
      have h4 : (FG.filter (fun S => decide (none ∈ S) == true)).card = (chainVec B k).2 := by
        rw [← heK_lp, filter_card_mapFamily]; exact hFk_v1
      rw [h1, h2, h3, h4]

/-- Total cardinality bound on `maxSunflowerFree (m * (k + 1) + 2)` from `chainVec B k`. -/
theorem chainVec_sum_le_maxSunflowerFree {β : Type*} [Fintype β] [DecidableEq β] {m : ℕ}
    (B : TwoPortBlock β) (hcard : Fintype.card β = m + 2) (k : ℕ) :
    (chainVec B k).1 + (chainVec B k).2 ≤ maxSunflowerFree (m * (k + 1) + 2) := by
  rcases exists_chain_family B hcard k with ⟨F, lp, _, hF_sf, hv0, hv1⟩
  rw [← hv0, ← hv1, card_split_port]
  exact card_le_maxSunflowerFree (isStrongSF_imp_isThreeSFGen hF_sf)

end C49aSunflower.Gluing
