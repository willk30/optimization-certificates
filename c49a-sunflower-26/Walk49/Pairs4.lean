import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe4Part0 : [r432, r433, r434, r435, r436, r437, r438, r439, r440].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part1 : [r441, r442, r443, r444, r445, r446, r447, r448, r449].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part2 : [r450, r451, r452, r453, r454, r455, r456, r457, r458].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part3 : [r459, r460, r461, r462, r463, r464, r465, r466, r467].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part4 : [r468, r469, r470, r471, r472, r473, r474, r475, r476].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part5 : [r477, r478, r479, r480, r481, r482, r483, r484, r485].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part6 : [r486, r487, r488, r489, r490, r491, r492, r493, r494].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part7 : [r495, r496, r497, r498, r499, r500, r501, r502, r503].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part8 : [r504, r505, r506, r507, r508, r509, r510, r511, r512].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part9 : [r513, r514, r515, r516, r517, r518, r519, r520, r521].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part10 : [r522, r523, r524, r525, r526, r527, r528, r529, r530].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe4Part11 : [r531, r532, r533, r534, r535, r536, r537, r538, r539].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe4Part : [r432, r433, r434, r435, r436, r437, r438, r439, r440, r441, r442, r443, r444, r445, r446, r447, r448, r449, r450, r451, r452, r453, r454, r455, r456, r457, r458, r459, r460, r461, r462, r463, r464, r465, r466, r467, r468, r469, r470, r471, r472, r473, r474, r475, r476, r477, r478, r479, r480, r481, r482, r483, r484, r485, r486, r487, r488, r489, r490, r491, r492, r493, r494, r495, r496, r497, r498, r499, r500, r501, r502, r503, r504, r505, r506, r507, r508, r509, r510, r511, r512, r513, r514, r515, r516, r517, r518, r519, r520, r521, r522, r523, r524, r525, r526, r527, r528, r529, r530, r531, r532, r533, r534, r535, r536, r537, r538, r539].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe4Part0 (joinAll safe4Part1 (joinAll safe4Part2 (joinAll safe4Part3 (joinAll safe4Part4 (joinAll safe4Part5 (joinAll safe4Part6 (joinAll safe4Part7 (joinAll safe4Part8 (joinAll safe4Part9 (joinAll safe4Part10 safe4Part11)))))))))))

end Walk49.Data
