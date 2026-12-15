import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe10Part0 : [r1080, r1081, r1082, r1083, r1084, r1085, r1086, r1087, r1088].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part1 : [r1089, r1090, r1091, r1092, r1093, r1094, r1095, r1096, r1097].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part2 : [r1098, r1099, r1100, r1101, r1102, r1103, r1104, r1105, r1106].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part3 : [r1107, r1108, r1109, r1110, r1111, r1112, r1113, r1114, r1115].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part4 : [r1116, r1117, r1118, r1119, r1120, r1121, r1122, r1123, r1124].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part5 : [r1125, r1126, r1127, r1128, r1129, r1130, r1131, r1132, r1133].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part6 : [r1134, r1135, r1136, r1137, r1138, r1139, r1140, r1141, r1142].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part7 : [r1143, r1144, r1145, r1146, r1147, r1148, r1149, r1150, r1151].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part8 : [r1152, r1153, r1154, r1155, r1156, r1157, r1158, r1159, r1160].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part9 : [r1161, r1162, r1163, r1164, r1165, r1166, r1167, r1168, r1169].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part10 : [r1170, r1171, r1172, r1173, r1174, r1175, r1176, r1177, r1178].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe10Part11 : [r1179, r1180, r1181, r1182, r1183, r1184, r1185, r1186, r1187].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe10Part : [r1080, r1081, r1082, r1083, r1084, r1085, r1086, r1087, r1088, r1089, r1090, r1091, r1092, r1093, r1094, r1095, r1096, r1097, r1098, r1099, r1100, r1101, r1102, r1103, r1104, r1105, r1106, r1107, r1108, r1109, r1110, r1111, r1112, r1113, r1114, r1115, r1116, r1117, r1118, r1119, r1120, r1121, r1122, r1123, r1124, r1125, r1126, r1127, r1128, r1129, r1130, r1131, r1132, r1133, r1134, r1135, r1136, r1137, r1138, r1139, r1140, r1141, r1142, r1143, r1144, r1145, r1146, r1147, r1148, r1149, r1150, r1151, r1152, r1153, r1154, r1155, r1156, r1157, r1158, r1159, r1160, r1161, r1162, r1163, r1164, r1165, r1166, r1167, r1168, r1169, r1170, r1171, r1172, r1173, r1174, r1175, r1176, r1177, r1178, r1179, r1180, r1181, r1182, r1183, r1184, r1185, r1186, r1187].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe10Part0 (joinAll safe10Part1 (joinAll safe10Part2 (joinAll safe10Part3 (joinAll safe10Part4 (joinAll safe10Part5 (joinAll safe10Part6 (joinAll safe10Part7 (joinAll safe10Part8 (joinAll safe10Part9 (joinAll safe10Part10 safe10Part11)))))))))))

end Walk49.Data
