module

public import C49a.Gluing

@[expose] public section
namespace C49aSunflower.Trie

inductive T where
  | nil
  | tip
  | fork (l r : T)

def empty : T → Bool
  | .nil => true
  | _ => false

/-- Branches with exactly two ones cannot have equal pairwise intersections. -/
noncomputable def avoid (n : ℕ) : T → T → T → Bool :=
  Nat.rec (motive := fun _ => T → T → T → Bool)
    (fun x y z => empty x || empty y || empty z)
    (fun _ recu x y z =>
      T.casesOn x true false (fun a b =>
      T.casesOn y true false (fun c d =>
      T.casesOn z true false (fun e f =>
        recu a c e && recu b c e && recu a d e && recu a c f && recu b d f)))) n

noncomputable def safe (n : ℕ) : T → Bool :=
  Nat.rec (motive := fun _ => T → Bool)
    (fun t => T.casesOn t true true (fun _ _ => false))
    (fun k recu t => T.casesOn t true false (fun a b =>
      recu a && recu b && avoid k a a b)) n

def size : T → ℕ
  | .nil => 0
  | .tip => 1
  | .fork a b => size a + size b
end C49aSunflower.Trie
