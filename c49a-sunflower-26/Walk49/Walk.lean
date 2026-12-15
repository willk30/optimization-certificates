import C49a.Asymptotics
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.FinCases

/- A finite-state gluing lemma. The relation R records triples allowed by the prefix.
The family at a state consists of all legal suffixes. -/
namespace Walk49
open C49aSunflower C49aSunflower.Gluing

abbrev Rel3 (Q : Type) := Q → Q → Q → Prop
abbrev Fam (Q A : Type) := Q → Finset (Finset A)
abbrev Edges (P Q B : Type) := P → Fam Q B
variable {P Q A B : Type} [DecidableEq A] [DecidableEq B]

def Strong (R : Rel3 Q) (F : Fam Q A) : Prop :=
  ∀ ⦃i j k⦄, R i j k → ∀ x ∈ F i, ∀ y ∈ F j, ∀ z ∈ F k,
    IsInterEq x y z → i=j ∧ j=k ∧ x=y ∧ y=z

def Layer (R : Rel3 P) (S : Rel3 Q) (E : Edges P Q B) : Prop :=
  ∀ ⦃i j k⦄, R i j k → ∀ a b c, ∀ x ∈ E i a, ∀ y ∈ E j b, ∀ z ∈ E k c,
    IsInterEq x y z → S a b c ∧ (a=b → b=c → i=j ∧ j=k ∧ x=y ∧ y=z)

theorem split {x y z : Finset B} {u v w : Finset A}
    (h : IsInterEq (x.disjSum u) (y.disjSum v) (z.disjSum w)) :
    IsInterEq x y z ∧ IsInterEq u v w := by
  have decomp (d e : Finset B) (p q : Finset A) :
      d.disjSum p ∩ e.disjSum q = (d ∩ e).disjSum (p ∩ q) := by
    ext a
    cases a <;> simp
  unfold IsInterEq at *
  simp only [decomp, Finset.disjSum_inj] at h
  exact ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩

variable [Fintype Q]
def choices (E : Edges P Q B) (F : Fam Q A) (i : P) :
    Finset (Σ _ : Q, Finset B × Finset A) :=
  Finset.univ.sigma fun j => E i j ×ˢ F j

def emit (p : Σ _ : Q, Finset B × Finset A) := p.2.1.disjSum p.2.2

def prepend (E : Edges P Q B) (F : Fam Q A) : Fam P (B ⊕ A) :=
  fun i => (choices E F i).image emit

theorem recover {R : Rel3 P} {S : Rel3 Q} {E : Edges P Q B} {F : Fam Q A}
    (hE : Layer R S E) (hF : Strong S F) {i j k} (r : R i j k)
    {p q t} (hp : p ∈ choices E F i) (hq : q ∈ choices E F j) (ht : t ∈ choices E F k)
    (h : IsInterEq (emit p) (emit q) (emit t)) :
    i=j ∧ j=k ∧ p=q ∧ q=t := by
  rcases p with ⟨a,x,u⟩
  rcases q with ⟨b,y,v⟩
  rcases t with ⟨c,z,w⟩
  simp only [choices, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product] at hp hq ht
  obtain ⟨h1,h2⟩ := split h
  obtain ⟨s,eq⟩ := hE r a b c x hp.1 y hq.1 z ht.1 h1
  obtain ⟨e,f,g,l⟩ := hF s u hp.2 v hq.2 w ht.2 h2
  obtain ⟨m,n,o,p⟩ := eq e f
  subst b c y z v w
  exact ⟨m,n,rfl,rfl⟩

theorem prepend_strong {R : Rel3 P} {S : Rel3 Q} {E : Edges P Q B} {F : Fam Q A}
    (hE : Layer R S E) (hF : Strong S F) : Strong R (prepend E F) := by
  intro i j k r x hx y hy z hz h
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨a,b,c,d⟩ := recover hE hF r hp hq ht h
  exact ⟨a,b,congrArg emit c,congrArg emit d⟩

theorem prepend_card {R : Rel3 P} {S : Rel3 Q} {E : Edges P Q B} {F : Fam Q A}
    (hE : Layer R S E) (hF : Strong S F) {i} (r : R i i i) :
    (prepend E F i).card = ∑ j, (E i j).card * (F j).card := by
  have inj : Set.InjOn emit (↑(choices E F i) : Set (Σ _ : Q, Finset B × Finset A)) := by
    intro p hp q hq he
    have h : IsInterEq (emit p) (emit q) (emit q) := by rw [he]; exact ⟨rfl,rfl⟩
    exact (recover hE hF r hp hq hq h).2.2.1
  rw [prepend, Finset.card_image_iff.mpr inj, choices, Finset.card_sigma]
  simp only [Finset.card_product]

def count (M : Q → Q → ℕ) (last : Q → ℕ) : ℕ → Q → ℕ
  | 0 => last
  | k+1 => fun i => ∑ j, M i j * count M last k j

theorem walks {R : Rel3 Q} {E : Edges Q Q B} {F : Fam Q A}
    [Fintype B] [Fintype A] (diag : ∀ i, R i i i) (hE : Layer R R E) (hF : Strong R F)
    (k : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (G : Fam Q T),
    Fintype.card T = k * Fintype.card B + Fintype.card A ∧ Strong R G ∧
    ∀ i, (G i).card = count (fun i j => (E i j).card) (fun j => (F j).card) k i := by
  induction k with
  | zero => exact ⟨A, inferInstance, inferInstance, F, by simp, hF, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,t,te,G,hT,hG,hc⟩ := ih
    refine ⟨B ⊕ T, inferInstance, inferInstance, prepend E G, ?_, prepend_strong hE hG, ?_⟩
    · rw [Fintype.card_sum, hT, Nat.succ_mul]; omega
    · intro i
      rw [prepend_card hE hG (diag i), count]
      simp only [hc]

end Walk49
