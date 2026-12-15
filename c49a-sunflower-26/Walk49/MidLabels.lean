import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem midRouting0 : [mid0, mid1, mid2, mid3, mid4, mid6, mid8, mid9, mid10, mid11, mid12, mid13, mid14, mid16, mid18, mid19].all (check midFields links) = true := by decide +kernel
private theorem midRouting1 : [mid20, mid22, mid24, mid25].all (check midFields links) = true := by decide +kernel
private theorem midRouting2 : [mid26].all (check midFields links) = true := by decide +kernel
private theorem midRouting3 : [mid27].all (check midFields links) = true := by decide +kernel
private theorem midRouting4 : [mid28, mid30, mid32, mid33, mid34, mid35, mid39, mid40, mid41, mid47, mid51].all (check midFields links) = true := by decide +kernel
private theorem midRouting5 : [mid53].all (check midFields links) = true := by decide +kernel
private theorem midRouting6 : [mid55].all (check midFields links) = true := by decide +kernel
private theorem midRouting7 : [mid57].all (check midFields links) = true := by decide +kernel
private theorem midRouting8 : [mid58, mid60, mid62].all (check midFields links) = true := by decide +kernel
private theorem midRouting9 : [mid63, mid66, mid70, mid73, mid74, mid76].all (check midFields links) = true := by decide +kernel
private theorem midRouting10 : [mid78, mid83].all (check midFields links) = true := by decide +kernel
private theorem midRouting11 : [mid86, mid87, mid92, mid93, mid94, mid98, mid99, mid100, mid101, mid102].all (check midFields links) = true := by decide +kernel
private theorem midRouting12 : [mid106, mid107, mid111, mid112, mid113, mid116, mid117, mid120, mid121, mid122, mid126].all (check midFields links) = true := by decide +kernel
theorem midRouting : midFields.all (check midFields links) = true := by
  exact (joinAll midRouting0 (joinAll midRouting1 (joinAll midRouting2 (joinAll midRouting3 (joinAll midRouting4 (joinAll midRouting5 (joinAll midRouting6 (joinAll midRouting7 (joinAll midRouting8 (joinAll midRouting9 (joinAll midRouting10 (joinAll midRouting11 midRouting12))))))))))))

private theorem midRegular0 : [mid0, mid1, mid2, mid3, mid4, mid6, mid8, mid9, mid10, mid11, mid12, mid13, mid14, mid16, mid18, mid19].all regular = true := by decide +kernel
private theorem midRegular1 : [mid20, mid22, mid24, mid25].all regular = true := by decide +kernel
private theorem midRegular2 : [mid26].all regular = true := by decide +kernel
private theorem midRegular3 : [mid27].all regular = true := by decide +kernel
private theorem midRegular4 : [mid28, mid30, mid32, mid33, mid34, mid35, mid39, mid40, mid41, mid47, mid51].all regular = true := by decide +kernel
private theorem midRegular5 : [mid53].all regular = true := by decide +kernel
private theorem midRegular6 : [mid55].all regular = true := by decide +kernel
private theorem midRegular7 : [mid57].all regular = true := by decide +kernel
private theorem midRegular8 : [mid58, mid60, mid62].all regular = true := by decide +kernel
private theorem midRegular9 : [mid63, mid66, mid70, mid73, mid74, mid76].all regular = true := by decide +kernel
private theorem midRegular10 : [mid78, mid83].all regular = true := by decide +kernel
private theorem midRegular11 : [mid86, mid87, mid92, mid93, mid94, mid98, mid99, mid100, mid101, mid102].all regular = true := by decide +kernel
private theorem midRegular12 : [mid106, mid107, mid111, mid112, mid113, mid116, mid117, mid120, mid121, mid122, mid126].all regular = true := by decide +kernel
theorem midRegular : midFields.all regular = true := by
  exact (joinAll midRegular0 (joinAll midRegular1 (joinAll midRegular2 (joinAll midRegular3 (joinAll midRegular4 (joinAll midRegular5 (joinAll midRegular6 (joinAll midRegular7 (joinAll midRegular8 (joinAll midRegular9 (joinAll midRegular10 (joinAll midRegular11 midRegular12))))))))))))

end Walk49.Data
