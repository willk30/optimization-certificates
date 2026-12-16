import Data
import Growth
namespace Walk49.Data
open C49aSunflower C49aSunflower.Gluing C49aSunflower.Trie
set_option maxRecDepth 30000
set_option maxHeartbeats 0

instance (i j k : State) : Decidable (allowed i j k) := by unfold allowed; infer_instance

theorem clean : ∀ i j : State, safe 15 (edge i j) = true := by decide +kernel

theorem routes : ∀ i j k a b c : State, allowed i j k →
    (allowed a b c ∧ (a = b → b = c → i = j ∧ j = k)) ∨
    avoid 15 (edge i a) (edge j b) (edge k c) = true := by decide +kernel
/-- Convert a natural-number bitmask `m` to a subset of `Fin n`. -/
def natToFinset (n : ℕ) (m : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.val)

@[simp]
theorem mem_natToFinset {n : ℕ} {m : Nat} {i : Fin n} :
    i ∈ natToFinset n m ↔ m.testBit i.val = true := by
  simp [natToFinset]

theorem natToFinset_inter (n : ℕ) (a b : Nat) :
    natToFinset n (a &&& b) = natToFinset n a ∩ natToFinset n b := by
  ext i
  simp [Nat.testBit_and]

theorem natToFinset_inj {n : ℕ} {a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (heq : natToFinset n a = natToFinset n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hmem := Finset.ext_iff.mp heq ⟨k, hk⟩
    simp only [mem_natToFinset] at hmem
    cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp_all
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

theorem compat_of_inter {n a b c : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (h : IsInterEq (natToFinset n a) (natToFinset n b) (natToFinset n c)) :
    Compat a b c := by
  obtain ⟨p,q⟩ := h
  rw [← natToFinset_inter, ← natToFinset_inter] at p q
  have hab : a &&& b < 2^n := lt_of_le_of_lt Nat.and_le_left ha
  have hac : a &&& c < 2^n := lt_of_le_of_lt Nat.and_le_left ha
  have hbc : b &&& c < 2^n := lt_of_le_of_lt Nat.and_le_left hb
  intro k
  simp only [← Nat.testBit_and, natToFinset_inj hab hac p, (natToFinset_inj hab hac p).symm.trans
    (natToFinset_inj hab hbc q), and_self]


def family : Edges State State (Fin 15) :=
  fun i j => (words (edge i j)).image (natToFinset 15)

theorem sizes (i j : State) : (family i j).card = M i j := by
  have inj : Set.InjOn (natToFinset 15) (↑(words (edge i j)) : Set ℕ) := by
    intro x hx y hy h
    exact natToFinset_inj (safe_lt _ _ (clean i j) hx) (safe_lt _ _ (clean i j) hy) h
  have counts : ∀ a b, size (edge a b) = M a b := by decide +kernel
  rw [family, Finset.card_image_iff.mpr inj, card_words, counts]

theorem labels : Layer allowed allowed family := by
  intro i j k h a b c x hx y hy z hz he
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
  have hc := compat_of_inter (safe_lt _ _ (clean i a) hu) (safe_lt _ _ (clean j b) hv) he
  rcases routes i j k a b c h with ⟨ok, back⟩ | no
  · refine ⟨ok, ?_⟩
    intro ab bc
    obtain ⟨ij,jk⟩ := back ab bc
    subst c b k j
    obtain ⟨rfl, rfl⟩ := safe_sound _ _ (clean i a) hu hv hw hc
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact (avoid_sound _ _ _ _ no hu hv hw hc).elim

#print axioms Walk49.Data.labels
#print axioms Walk49.Data.sizes
end Walk49.Data
