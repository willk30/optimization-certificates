import Buckets
import Belong
import Unpack
import MidLabels
import HiLabels
import Pairs0
import Pairs1
import Pairs2
import Pairs3
import Pairs4
import Pairs5
import Pairs6
import Pairs7
import Pairs8
import Pairs9
import Pairs10
import Pairs11
import Pairs12
import Pairs13
import Pairs14
import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem transfer {l : List Row} (hl : l.all (fun x => rows.all (test x)) = true)
    (he : rows = l) : rows.all (fun x => rows.all (test x)) = true := by
  exact congrArg (fun z : List Row => z.all (fun x => rows.all (test x))) he |>.trans hl

theorem diagonal : rows.all (fun x => rows.all (test x)) = true := by
  exact transfer (joinAll safe0Part (joinAll safe1Part (joinAll safe2Part (joinAll safe3Part (joinAll safe4Part (joinAll safe5Part (joinAll safe6Part (joinAll safe7Part (joinAll safe8Part (joinAll safe9Part (joinAll safe10Part (joinAll safe11Part (joinAll safe12Part (joinAll safe13Part safe14Part)))))))))))))) rfl

theorem verified : Certificate book rows cols :=
  ⟨sameBook, unique, covers, sources, targets, lows, midRouting, hiRouting,
    midRegular, hiRegular, diagonal⟩
#print axioms verified
end Walk49.Data
