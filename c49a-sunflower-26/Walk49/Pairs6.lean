import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe6Part0 : [r648, r649, r650, r651, r652, r653, r654, r655, r656].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part1 : [r657, r658, r659, r660, r661, r662, r663, r664, r665].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part2 : [r666, r667, r668, r669, r670, r671, r672, r673, r674].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part3 : [r675, r676, r677, r678, r679, r680, r681, r682, r683].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part4 : [r684, r685, r686, r687, r688, r689, r690, r691, r692].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part5 : [r693, r694, r695, r696, r697, r698, r699, r700, r701].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part6 : [r702, r703, r704, r705, r706, r707, r708, r709, r710].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part7 : [r711, r712, r713, r714, r715, r716, r717, r718, r719].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part8 : [r720, r721, r722, r723, r724, r725, r726, r727, r728].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part9 : [r729, r730, r731, r732, r733, r734, r735, r736, r737].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part10 : [r738, r739, r740, r741, r742, r743, r744, r745, r746].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe6Part11 : [r747, r748, r749, r750, r751, r752, r753, r754, r755].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe6Part : [r648, r649, r650, r651, r652, r653, r654, r655, r656, r657, r658, r659, r660, r661, r662, r663, r664, r665, r666, r667, r668, r669, r670, r671, r672, r673, r674, r675, r676, r677, r678, r679, r680, r681, r682, r683, r684, r685, r686, r687, r688, r689, r690, r691, r692, r693, r694, r695, r696, r697, r698, r699, r700, r701, r702, r703, r704, r705, r706, r707, r708, r709, r710, r711, r712, r713, r714, r715, r716, r717, r718, r719, r720, r721, r722, r723, r724, r725, r726, r727, r728, r729, r730, r731, r732, r733, r734, r735, r736, r737, r738, r739, r740, r741, r742, r743, r744, r745, r746, r747, r748, r749, r750, r751, r752, r753, r754, r755].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe6Part0 (joinAll safe6Part1 (joinAll safe6Part2 (joinAll safe6Part3 (joinAll safe6Part4 (joinAll safe6Part5 (joinAll safe6Part6 (joinAll safe6Part7 (joinAll safe6Part8 (joinAll safe6Part9 (joinAll safe6Part10 safe6Part11)))))))))))

end Walk49.Data
