import Parameters
import C49a.CoreMasks

namespace Walk49
open C49aSunflower C49aSunflower.Gluing C49aSunflower.CoreMasks
abbrev Grid := Fin 4 ⊕ Fin 10 ⊕ Fin 10

def bits (n a : ℕ) := Finset.univ.filter (fun k : Fin n => a.testBit k.val = true)

theorem masked {n a b c : ℕ} (ha : a<2^n) (hb : b<2^n) (hc : c<2^n)
    (h : IsInterEq (bits n a) (bits n b) (bits n c)) : flowerMask a b c = true := by
  apply (flowerMask_eq_true_iff a b c).mpr
  intro i
  by_cases hi : i < n
  · have f := Finset.ext_iff.mp h.1 (⟨i,hi⟩ : Fin n)
    have g := Finset.ext_iff.mp h.2 (⟨i,hi⟩ : Fin n)
    simp only [bits,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] at f g
    cases h₁ : a.testBit i <;> cases h₂ : b.testBit i <;> cases h₃ : c.testBit i <;>
      simp_all
  · have le : 2^n ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le le),Nat.testBit_lt_two_pow (hb.trans_le le),
      Nat.testBit_lt_two_pow (hc.trans_le le)]
    decide

structure Box where
  lo : ℕ
  mid : List ℕ
  hi : List ℕ
deriving DecidableEq, Repr

abbrev Book := State → State → List Box
abbrev Entry := Σ _ : Box, ℕ × ℕ
def pool (l : List Box) : Finset Entry :=
  l.toFinset.sigma fun x => x.mid.toFinset ×ˢ x.hi.toFinset
def encode (x : Entry) : Finset Grid :=
  (bits 4 x.1.lo).disjSum ((bits 10 x.2.1).disjSum (bits 10 x.2.2))
def family (b : Book) : Edges State State Grid := fun i j => (pool (b i j)).image encode

def fits (x : Box) : Prop :=
  x.lo < 16 ∧ x.mid.Nodup ∧ x.hi.Nodup ∧ (∀ m ∈ x.mid, m<1024) ∧ (∀ t ∈ x.hi, t<1024)
instance (x : Box) : Decidable (fits x) := by unfold fits; infer_instance
def shape (b : Book) : Prop :=
  ∀ i j, (b i j).Nodup ∧ (∀ r ∈ b i j, fits r) ∧
    ((b i j).map fun r => r.mid.length * r.hi.length).sum = M i j
instance (b : Book) : Decidable (shape b) := by unfold shape; infer_instance
instance (i j k : State) : Decidable (allowed i j k) := by unfold allowed; infer_instance
def hit (xs ys zs : List ℕ) : Bool :=
  xs.any fun x => ys.any fun y => zs.any fun z => flowerMask x y z
def clean (xs : List ℕ) : Bool :=
  xs.all fun x => xs.all fun y => xs.all fun z =>
    !(flowerMask x y z) || ((x == y) && (y == z))

def gate (i j k a b c : State) (x y z : Box) : Bool :=
  if flowerMask x.lo y.lo z.lo && hit x.mid y.mid z.mid && hit x.hi y.hi z.hi then
    decide (allowed a b c) && (!(decide (a=b ∧ b=c)) ||
      (decide (i=j ∧ j=k ∧ x=y ∧ y=z) && clean x.mid && clean x.hi))
  else true

def safe (book : Book) : Prop :=
  ∀ i j k : State, allowed i j k → ∀ a b c : State,
    (allowed a b c ∧ ¬(a=b ∧ b=c)) ∨
    (∀ x ∈ book i a, ∀ y ∈ book j b, ∀ z ∈ book k c, gate i j k a b c x y z = true)
instance (b : Book) : Decidable (safe b) := by unfold safe; infer_instance
end Walk49
