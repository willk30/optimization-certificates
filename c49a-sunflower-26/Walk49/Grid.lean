import Sizes
namespace Walk49.Fast
open C49aSunflower.CoreMasks

/-- Bit z of the result marks a possible third word on n coordinates.
At each new coordinate the third bit is forced to 1, forced to 0, or free. -/
def third (x y : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let b := third x y k
    if x.testBit k then
      if y.testBit k then b <<< (2^k) else b
    else if y.testBit k then b else b ||| (b <<< (2^k))

def unionOf {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a::as => f a ||| unionOf f as

def possible (xs ys : List ℕ) : ℕ :=
  unionOf (fun x => unionOf (fun y => third x y 10) ys) xs

def words (l : List ℕ) := unionOf (fun n => 2^n) l
def isolated (l : List ℕ) : Bool :=
  l.all fun x => l.all fun y =>
    (third x y 10 &&& words l) == (if x == y then 2^x else 0)

/-- Each field stores its value, a bit offset, the set of rows containing it
and a packed sequence of candidate sets, one for each second field. -/
structure Bucket (α : Type) where
  val : α
  offset : ℕ
  members : ℕ
  answers : ℕ
deriving DecidableEq

def chunk {α : Type} (x y : Bucket α) := (x.answers >>> y.offset) &&& (2^1554-1)
def scan {α : Type} (fs : List (Bucket α)) (p : α → Bool) : ℕ :=
  unionOf (fun f => if p f.val then f.members else 0) fs

def check {α : Type} (fs : List (Bucket α)) (p : α → α → α → Bool) (x : Bucket α) :=
  fs.all fun y => chunk x y == scan fs (p x.val y.val)

def beginOK (i j k : State) := decide (allowed i j k)
def endRisk (i j k : State) := !(decide (allowed i j k)) || decide (i=j ∧ j=k)
def links (u v w : List ℕ) := (possible u v &&& words w) != 0

structure Row where
  idx : ℕ
  src : Bucket State
  dst : Bucket State
  lo : Bucket ℕ
  mid : Bucket (List ℕ)
  hi : Bucket (List ℕ)

def Row.box (r : Row) : Box := ⟨r.lo.val,r.mid.val,r.hi.val⟩

structure Columns where
  src : List (Bucket State)
  dst : List (Bucket State)
  lo : List (Bucket ℕ)
  mid : List (Bucket (List ℕ))
  hi : List (Bucket (List ℕ))

def test (x y : Row) : Bool :=
  (chunk x.src y.src &&& chunk x.dst y.dst &&& chunk x.lo y.lo &&&
   chunk x.mid y.mid &&& chunk x.hi y.hi) == (if x.idx == y.idx then 2^x.idx else 0)
end Walk49.Fast
