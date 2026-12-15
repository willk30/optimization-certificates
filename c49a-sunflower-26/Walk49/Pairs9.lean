import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe9Part0 : [r972, r973, r974, r975, r976, r977, r978, r979, r980].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part1 : [r981, r982, r983, r984, r985, r986, r987, r988, r989].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part2 : [r990, r991, r992, r993, r994, r995, r996, r997, r998].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part3 : [r999, r1000, r1001, r1002, r1003, r1004, r1005, r1006, r1007].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part4 : [r1008, r1009, r1010, r1011, r1012, r1013, r1014, r1015, r1016].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part5 : [r1017, r1018, r1019, r1020, r1021, r1022, r1023, r1024, r1025].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part6 : [r1026, r1027, r1028, r1029, r1030, r1031, r1032, r1033, r1034].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part7 : [r1035, r1036, r1037, r1038, r1039, r1040, r1041, r1042, r1043].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part8 : [r1044, r1045, r1046, r1047, r1048, r1049, r1050, r1051, r1052].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part9 : [r1053, r1054, r1055, r1056, r1057, r1058, r1059, r1060, r1061].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part10 : [r1062, r1063, r1064, r1065, r1066, r1067, r1068, r1069, r1070].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe9Part11 : [r1071, r1072, r1073, r1074, r1075, r1076, r1077, r1078, r1079].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe9Part : [r972, r973, r974, r975, r976, r977, r978, r979, r980, r981, r982, r983, r984, r985, r986, r987, r988, r989, r990, r991, r992, r993, r994, r995, r996, r997, r998, r999, r1000, r1001, r1002, r1003, r1004, r1005, r1006, r1007, r1008, r1009, r1010, r1011, r1012, r1013, r1014, r1015, r1016, r1017, r1018, r1019, r1020, r1021, r1022, r1023, r1024, r1025, r1026, r1027, r1028, r1029, r1030, r1031, r1032, r1033, r1034, r1035, r1036, r1037, r1038, r1039, r1040, r1041, r1042, r1043, r1044, r1045, r1046, r1047, r1048, r1049, r1050, r1051, r1052, r1053, r1054, r1055, r1056, r1057, r1058, r1059, r1060, r1061, r1062, r1063, r1064, r1065, r1066, r1067, r1068, r1069, r1070, r1071, r1072, r1073, r1074, r1075, r1076, r1077, r1078, r1079].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe9Part0 (joinAll safe9Part1 (joinAll safe9Part2 (joinAll safe9Part3 (joinAll safe9Part4 (joinAll safe9Part5 (joinAll safe9Part6 (joinAll safe9Part7 (joinAll safe9Part8 (joinAll safe9Part9 (joinAll safe9Part10 safe9Part11)))))))))))

end Walk49.Data
