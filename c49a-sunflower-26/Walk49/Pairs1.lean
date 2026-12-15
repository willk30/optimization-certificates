import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe1Part0 : [r108, r109, r110, r111, r112, r113, r114, r115, r116].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part1 : [r117, r118, r119, r120, r121, r122, r123, r124, r125].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part2 : [r126, r127, r128, r129, r130, r131, r132, r133, r134].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part3 : [r135, r136, r137, r138, r139, r140, r141, r142, r143].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part4 : [r144, r145, r146, r147, r148, r149, r150, r151, r152].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part5 : [r153, r154, r155, r156, r157, r158, r159, r160, r161].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part6 : [r162, r163, r164, r165, r166, r167, r168, r169, r170].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part7 : [r171, r172, r173, r174, r175, r176, r177, r178, r179].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part8 : [r180, r181, r182, r183, r184, r185, r186, r187, r188].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part9 : [r189, r190, r191, r192, r193, r194, r195, r196, r197].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part10 : [r198, r199, r200, r201, r202, r203, r204, r205, r206].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe1Part11 : [r207, r208, r209, r210, r211, r212, r213, r214, r215].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe1Part : [r108, r109, r110, r111, r112, r113, r114, r115, r116, r117, r118, r119, r120, r121, r122, r123, r124, r125, r126, r127, r128, r129, r130, r131, r132, r133, r134, r135, r136, r137, r138, r139, r140, r141, r142, r143, r144, r145, r146, r147, r148, r149, r150, r151, r152, r153, r154, r155, r156, r157, r158, r159, r160, r161, r162, r163, r164, r165, r166, r167, r168, r169, r170, r171, r172, r173, r174, r175, r176, r177, r178, r179, r180, r181, r182, r183, r184, r185, r186, r187, r188, r189, r190, r191, r192, r193, r194, r195, r196, r197, r198, r199, r200, r201, r202, r203, r204, r205, r206, r207, r208, r209, r210, r211, r212, r213, r214, r215].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe1Part0 (joinAll safe1Part1 (joinAll safe1Part2 (joinAll safe1Part3 (joinAll safe1Part4 (joinAll safe1Part5 (joinAll safe1Part6 (joinAll safe1Part7 (joinAll safe1Part8 (joinAll safe1Part9 (joinAll safe1Part10 safe1Part11)))))))))))

end Walk49.Data
