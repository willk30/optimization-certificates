import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe5Part0 : [r540, r541, r542, r543, r544, r545, r546, r547, r548].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part1 : [r549, r550, r551, r552, r553, r554, r555, r556, r557].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part2 : [r558, r559, r560, r561, r562, r563, r564, r565, r566].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part3 : [r567, r568, r569, r570, r571, r572, r573, r574, r575].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part4 : [r576, r577, r578, r579, r580, r581, r582, r583, r584].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part5 : [r585, r586, r587, r588, r589, r590, r591, r592, r593].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part6 : [r594, r595, r596, r597, r598, r599, r600, r601, r602].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part7 : [r603, r604, r605, r606, r607, r608, r609, r610, r611].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part8 : [r612, r613, r614, r615, r616, r617, r618, r619, r620].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part9 : [r621, r622, r623, r624, r625, r626, r627, r628, r629].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part10 : [r630, r631, r632, r633, r634, r635, r636, r637, r638].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe5Part11 : [r639, r640, r641, r642, r643, r644, r645, r646, r647].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe5Part : [r540, r541, r542, r543, r544, r545, r546, r547, r548, r549, r550, r551, r552, r553, r554, r555, r556, r557, r558, r559, r560, r561, r562, r563, r564, r565, r566, r567, r568, r569, r570, r571, r572, r573, r574, r575, r576, r577, r578, r579, r580, r581, r582, r583, r584, r585, r586, r587, r588, r589, r590, r591, r592, r593, r594, r595, r596, r597, r598, r599, r600, r601, r602, r603, r604, r605, r606, r607, r608, r609, r610, r611, r612, r613, r614, r615, r616, r617, r618, r619, r620, r621, r622, r623, r624, r625, r626, r627, r628, r629, r630, r631, r632, r633, r634, r635, r636, r637, r638, r639, r640, r641, r642, r643, r644, r645, r646, r647].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe5Part0 (joinAll safe5Part1 (joinAll safe5Part2 (joinAll safe5Part3 (joinAll safe5Part4 (joinAll safe5Part5 (joinAll safe5Part6 (joinAll safe5Part7 (joinAll safe5Part8 (joinAll safe5Part9 (joinAll safe5Part10 safe5Part11)))))))))))

end Walk49.Data
