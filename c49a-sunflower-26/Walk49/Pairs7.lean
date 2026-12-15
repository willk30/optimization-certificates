import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe7Part0 : [r756, r757, r758, r759, r760, r761, r762, r763, r764].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part1 : [r765, r766, r767, r768, r769, r770, r771, r772, r773].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part2 : [r774, r775, r776, r777, r778, r779, r780, r781, r782].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part3 : [r783, r784, r785, r786, r787, r788, r789, r790, r791].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part4 : [r792, r793, r794, r795, r796, r797, r798, r799, r800].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part5 : [r801, r802, r803, r804, r805, r806, r807, r808, r809].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part6 : [r810, r811, r812, r813, r814, r815, r816, r817, r818].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part7 : [r819, r820, r821, r822, r823, r824, r825, r826, r827].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part8 : [r828, r829, r830, r831, r832, r833, r834, r835, r836].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part9 : [r837, r838, r839, r840, r841, r842, r843, r844, r845].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part10 : [r846, r847, r848, r849, r850, r851, r852, r853, r854].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe7Part11 : [r855, r856, r857, r858, r859, r860, r861, r862, r863].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe7Part : [r756, r757, r758, r759, r760, r761, r762, r763, r764, r765, r766, r767, r768, r769, r770, r771, r772, r773, r774, r775, r776, r777, r778, r779, r780, r781, r782, r783, r784, r785, r786, r787, r788, r789, r790, r791, r792, r793, r794, r795, r796, r797, r798, r799, r800, r801, r802, r803, r804, r805, r806, r807, r808, r809, r810, r811, r812, r813, r814, r815, r816, r817, r818, r819, r820, r821, r822, r823, r824, r825, r826, r827, r828, r829, r830, r831, r832, r833, r834, r835, r836, r837, r838, r839, r840, r841, r842, r843, r844, r845, r846, r847, r848, r849, r850, r851, r852, r853, r854, r855, r856, r857, r858, r859, r860, r861, r862, r863].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe7Part0 (joinAll safe7Part1 (joinAll safe7Part2 (joinAll safe7Part3 (joinAll safe7Part4 (joinAll safe7Part5 (joinAll safe7Part6 (joinAll safe7Part7 (joinAll safe7Part8 (joinAll safe7Part9 (joinAll safe7Part10 safe7Part11)))))))))))

end Walk49.Data
