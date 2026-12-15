import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe8Part0 : [r864, r865, r866, r867, r868, r869, r870, r871, r872].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part1 : [r873, r874, r875, r876, r877, r878, r879, r880, r881].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part2 : [r882, r883, r884, r885, r886, r887, r888, r889, r890].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part3 : [r891, r892, r893, r894, r895, r896, r897, r898, r899].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part4 : [r900, r901, r902, r903, r904, r905, r906, r907, r908].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part5 : [r909, r910, r911, r912, r913, r914, r915, r916, r917].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part6 : [r918, r919, r920, r921, r922, r923, r924, r925, r926].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part7 : [r927, r928, r929, r930, r931, r932, r933, r934, r935].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part8 : [r936, r937, r938, r939, r940, r941, r942, r943, r944].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part9 : [r945, r946, r947, r948, r949, r950, r951, r952, r953].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part10 : [r954, r955, r956, r957, r958, r959, r960, r961, r962].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe8Part11 : [r963, r964, r965, r966, r967, r968, r969, r970, r971].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe8Part : [r864, r865, r866, r867, r868, r869, r870, r871, r872, r873, r874, r875, r876, r877, r878, r879, r880, r881, r882, r883, r884, r885, r886, r887, r888, r889, r890, r891, r892, r893, r894, r895, r896, r897, r898, r899, r900, r901, r902, r903, r904, r905, r906, r907, r908, r909, r910, r911, r912, r913, r914, r915, r916, r917, r918, r919, r920, r921, r922, r923, r924, r925, r926, r927, r928, r929, r930, r931, r932, r933, r934, r935, r936, r937, r938, r939, r940, r941, r942, r943, r944, r945, r946, r947, r948, r949, r950, r951, r952, r953, r954, r955, r956, r957, r958, r959, r960, r961, r962, r963, r964, r965, r966, r967, r968, r969, r970, r971].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe8Part0 (joinAll safe8Part1 (joinAll safe8Part2 (joinAll safe8Part3 (joinAll safe8Part4 (joinAll safe8Part5 (joinAll safe8Part6 (joinAll safe8Part7 (joinAll safe8Part8 (joinAll safe8Part9 (joinAll safe8Part10 safe8Part11)))))))))))

end Walk49.Data
