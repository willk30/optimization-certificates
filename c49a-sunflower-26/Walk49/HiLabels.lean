import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem hiRouting0 : [hi0, hi1, hi5, hi7, hi8, hi9, hi10, hi11, hi12, hi13, hi15, hi16, hi17, hi18, hi19, hi20, hi21, hi22, hi23, hi25].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting1 : [hi26].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting2 : [hi27].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting3 : [hi29, hi30, hi31, hi33, hi34, hi35, hi36, hi37, hi38, hi40, hi41, hi42, hi43, hi44].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting4 : [hi45, hi46, hi47, hi48, hi49, hi50, hi51, hi52].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting5 : [hi54].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting6 : [hi56].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting7 : [hi59].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting8 : [hi61].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting9 : [hi64, hi65, hi66, hi67, hi68, hi69].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting10 : [hi70, hi71, hi72, hi75, hi77].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting11 : [hi79].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting12 : [hi80, hi81, hi82, hi84, hi85].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting13 : [hi88].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting14 : [hi89, hi90].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting15 : [hi91, hi94, hi95, hi96, hi97, hi103, hi104, hi105, hi108, hi109, hi110, hi114, hi115].all (check hiFields links) = true := by decide +kernel
private theorem hiRouting16 : [hi118, hi119, hi123, hi124, hi125].all (check hiFields links) = true := by decide +kernel
theorem hiRouting : hiFields.all (check hiFields links) = true := by
  exact (joinAll hiRouting0 (joinAll hiRouting1 (joinAll hiRouting2 (joinAll hiRouting3 (joinAll hiRouting4 (joinAll hiRouting5 (joinAll hiRouting6 (joinAll hiRouting7 (joinAll hiRouting8 (joinAll hiRouting9 (joinAll hiRouting10 (joinAll hiRouting11 (joinAll hiRouting12 (joinAll hiRouting13 (joinAll hiRouting14 (joinAll hiRouting15 hiRouting16))))))))))))))))

private theorem hiRegular0 : [hi0, hi1, hi5, hi7, hi8, hi9, hi10, hi11, hi12, hi13, hi15, hi16, hi17, hi18, hi19, hi20, hi21, hi22, hi23, hi25].all regular = true := by decide +kernel
private theorem hiRegular1 : [hi26].all regular = true := by decide +kernel
private theorem hiRegular2 : [hi27].all regular = true := by decide +kernel
private theorem hiRegular3 : [hi29, hi30, hi31, hi33, hi34, hi35, hi36, hi37, hi38, hi40, hi41, hi42, hi43, hi44].all regular = true := by decide +kernel
private theorem hiRegular4 : [hi45, hi46, hi47, hi48, hi49, hi50, hi51, hi52].all regular = true := by decide +kernel
private theorem hiRegular5 : [hi54].all regular = true := by decide +kernel
private theorem hiRegular6 : [hi56].all regular = true := by decide +kernel
private theorem hiRegular7 : [hi59].all regular = true := by decide +kernel
private theorem hiRegular8 : [hi61].all regular = true := by decide +kernel
private theorem hiRegular9 : [hi64, hi65, hi66, hi67, hi68, hi69].all regular = true := by decide +kernel
private theorem hiRegular10 : [hi70, hi71, hi72, hi75, hi77].all regular = true := by decide +kernel
private theorem hiRegular11 : [hi79].all regular = true := by decide +kernel
private theorem hiRegular12 : [hi80, hi81, hi82, hi84, hi85].all regular = true := by decide +kernel
private theorem hiRegular13 : [hi88].all regular = true := by decide +kernel
private theorem hiRegular14 : [hi89, hi90].all regular = true := by decide +kernel
private theorem hiRegular15 : [hi91, hi94, hi95, hi96, hi97, hi103, hi104, hi105, hi108, hi109, hi110, hi114, hi115].all regular = true := by decide +kernel
private theorem hiRegular16 : [hi118, hi119, hi123, hi124, hi125].all regular = true := by decide +kernel
theorem hiRegular : hiFields.all regular = true := by
  exact (joinAll hiRegular0 (joinAll hiRegular1 (joinAll hiRegular2 (joinAll hiRegular3 (joinAll hiRegular4 (joinAll hiRegular5 (joinAll hiRegular6 (joinAll hiRegular7 (joinAll hiRegular8 (joinAll hiRegular9 (joinAll hiRegular10 (joinAll hiRegular11 (joinAll hiRegular12 (joinAll hiRegular13 (joinAll hiRegular14 (joinAll hiRegular15 hiRegular16))))))))))))))))

end Walk49.Data
