import Grid

namespace Walk49.Fast
open C49aSunflower.CoreMasks

def holds {α : Type} [DecidableEq α] (l : List (Bucket α)) (x : Bucket α) (i : ℕ) :=
  x.members.testBit i && decide (x ∈ l)
def covered (c : Columns) (x : Row) :=
  holds c.src x.src x.idx && holds c.dst x.dst x.idx && holds c.lo x.lo x.idx &&
  holds c.mid x.mid x.idx && holds c.hi x.hi x.idx

def unpack (xs : List Row) : Book := fun i a =>
  xs.filterMap fun x => if x.src.val = i ∧ x.dst.val = a then some x.box else none

def regular (b : Bucket (List ℕ)) :=
  (b.val.all fun x => decide (x < 1024)) && isolated b.val

structure Certificate (d : Book) (rs : List Row) (c : Columns) : Prop where
  same : ∀ i a, unpack rs i a = d i a
  ids : (rs.map Row.idx).Nodup
  member : rs.all (covered c) = true
  source : c.src.all (check c.src beginOK) = true
  target : c.dst.all (check c.dst endRisk) = true
  low : c.lo.all (check c.lo flowerMask) = true
  middle : c.mid.all (check c.mid links) = true
  high : c.hi.all (check c.hi links) = true
  rm : c.mid.all regular = true
  rh : c.hi.all regular = true
  pairs : rs.all (fun x => rs.all (test x)) = true
end Walk49.Fast
