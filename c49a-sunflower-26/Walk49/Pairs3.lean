import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe3Part0 : [r324, r325, r326, r327, r328, r329, r330, r331, r332].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part1 : [r333, r334, r335, r336, r337, r338, r339, r340, r341].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part2 : [r342, r343, r344, r345, r346, r347, r348, r349, r350].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part3 : [r351, r352, r353, r354, r355, r356, r357, r358, r359].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part4 : [r360, r361, r362, r363, r364, r365, r366, r367, r368].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part5 : [r369, r370, r371, r372, r373, r374, r375, r376, r377].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part6 : [r378, r379, r380, r381, r382, r383, r384, r385, r386].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part7 : [r387, r388, r389, r390, r391, r392, r393, r394, r395].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part8 : [r396, r397, r398, r399, r400, r401, r402, r403, r404].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part9 : [r405, r406, r407, r408, r409, r410, r411, r412, r413].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part10 : [r414, r415, r416, r417, r418, r419, r420, r421, r422].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe3Part11 : [r423, r424, r425, r426, r427, r428, r429, r430, r431].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe3Part : [r324, r325, r326, r327, r328, r329, r330, r331, r332, r333, r334, r335, r336, r337, r338, r339, r340, r341, r342, r343, r344, r345, r346, r347, r348, r349, r350, r351, r352, r353, r354, r355, r356, r357, r358, r359, r360, r361, r362, r363, r364, r365, r366, r367, r368, r369, r370, r371, r372, r373, r374, r375, r376, r377, r378, r379, r380, r381, r382, r383, r384, r385, r386, r387, r388, r389, r390, r391, r392, r393, r394, r395, r396, r397, r398, r399, r400, r401, r402, r403, r404, r405, r406, r407, r408, r409, r410, r411, r412, r413, r414, r415, r416, r417, r418, r419, r420, r421, r422, r423, r424, r425, r426, r427, r428, r429, r430, r431].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe3Part0 (joinAll safe3Part1 (joinAll safe3Part2 (joinAll safe3Part3 (joinAll safe3Part4 (joinAll safe3Part5 (joinAll safe3Part6 (joinAll safe3Part7 (joinAll safe3Part8 (joinAll safe3Part9 (joinAll safe3Part10 safe3Part11)))))))))))

end Walk49.Data
