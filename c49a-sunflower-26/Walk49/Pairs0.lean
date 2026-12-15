import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe0Part0 : [r0, r1, r2, r3, r4, r5, r6, r7, r8].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part1 : [r9, r10, r11, r12, r13, r14, r15, r16, r17].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part2 : [r18, r19, r20, r21, r22, r23, r24, r25, r26].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part3 : [r27, r28, r29, r30, r31, r32, r33, r34, r35].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part4 : [r36, r37, r38, r39, r40, r41, r42, r43, r44].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part5 : [r45, r46, r47, r48, r49, r50, r51, r52, r53].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part6 : [r54, r55, r56, r57, r58, r59, r60, r61, r62].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part7 : [r63, r64, r65, r66, r67, r68, r69, r70, r71].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part8 : [r72, r73, r74, r75, r76, r77, r78, r79, r80].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part9 : [r81, r82, r83, r84, r85, r86, r87, r88, r89].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part10 : [r90, r91, r92, r93, r94, r95, r96, r97, r98].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe0Part11 : [r99, r100, r101, r102, r103, r104, r105, r106, r107].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe0Part : [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100, r101, r102, r103, r104, r105, r106, r107].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe0Part0 (joinAll safe0Part1 (joinAll safe0Part2 (joinAll safe0Part3 (joinAll safe0Part4 (joinAll safe0Part5 (joinAll safe0Part6 (joinAll safe0Part7 (joinAll safe0Part8 (joinAll safe0Part9 (joinAll safe0Part10 safe0Part11)))))))))))

end Walk49.Data
