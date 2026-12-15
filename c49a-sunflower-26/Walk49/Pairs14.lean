import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe14Part0 : [r1512, r1513, r1514, r1515, r1516, r1517, r1518, r1519, r1520].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe14Part1 : [r1521, r1522, r1523, r1524, r1525, r1526, r1527, r1528, r1529].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe14Part2 : [r1530, r1531, r1532, r1533, r1534, r1535, r1536, r1537, r1538].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe14Part3 : [r1539, r1540, r1541, r1542, r1543, r1544, r1545, r1546, r1547].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe14Part4 : [r1548, r1549, r1550, r1551, r1552, r1553].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe14Part : [r1512, r1513, r1514, r1515, r1516, r1517, r1518, r1519, r1520, r1521, r1522, r1523, r1524, r1525, r1526, r1527, r1528, r1529, r1530, r1531, r1532, r1533, r1534, r1535, r1536, r1537, r1538, r1539, r1540, r1541, r1542, r1543, r1544, r1545, r1546, r1547, r1548, r1549, r1550, r1551, r1552, r1553].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe14Part0 (joinAll safe14Part1 (joinAll safe14Part2 (joinAll safe14Part3 safe14Part4))))

end Walk49.Data
