import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe2Part0 : [r216, r217, r218, r219, r220, r221, r222, r223, r224].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part1 : [r225, r226, r227, r228, r229, r230, r231, r232, r233].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part2 : [r234, r235, r236, r237, r238, r239, r240, r241, r242].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part3 : [r243, r244, r245, r246, r247, r248, r249, r250, r251].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part4 : [r252, r253, r254, r255, r256, r257, r258, r259, r260].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part5 : [r261, r262, r263, r264, r265, r266, r267, r268, r269].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part6 : [r270, r271, r272, r273, r274, r275, r276, r277, r278].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part7 : [r279, r280, r281, r282, r283, r284, r285, r286, r287].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part8 : [r288, r289, r290, r291, r292, r293, r294, r295, r296].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part9 : [r297, r298, r299, r300, r301, r302, r303, r304, r305].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part10 : [r306, r307, r308, r309, r310, r311, r312, r313, r314].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe2Part11 : [r315, r316, r317, r318, r319, r320, r321, r322, r323].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe2Part : [r216, r217, r218, r219, r220, r221, r222, r223, r224, r225, r226, r227, r228, r229, r230, r231, r232, r233, r234, r235, r236, r237, r238, r239, r240, r241, r242, r243, r244, r245, r246, r247, r248, r249, r250, r251, r252, r253, r254, r255, r256, r257, r258, r259, r260, r261, r262, r263, r264, r265, r266, r267, r268, r269, r270, r271, r272, r273, r274, r275, r276, r277, r278, r279, r280, r281, r282, r283, r284, r285, r286, r287, r288, r289, r290, r291, r292, r293, r294, r295, r296, r297, r298, r299, r300, r301, r302, r303, r304, r305, r306, r307, r308, r309, r310, r311, r312, r313, r314, r315, r316, r317, r318, r319, r320, r321, r322, r323].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe2Part0 (joinAll safe2Part1 (joinAll safe2Part2 (joinAll safe2Part3 (joinAll safe2Part4 (joinAll safe2Part5 (joinAll safe2Part6 (joinAll safe2Part7 (joinAll safe2Part8 (joinAll safe2Part9 (joinAll safe2Part10 safe2Part11)))))))))))

end Walk49.Data
