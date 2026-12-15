import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe11Part0 : [r1188, r1189, r1190, r1191, r1192, r1193, r1194, r1195, r1196].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part1 : [r1197, r1198, r1199, r1200, r1201, r1202, r1203, r1204, r1205].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part2 : [r1206, r1207, r1208, r1209, r1210, r1211, r1212, r1213, r1214].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part3 : [r1215, r1216, r1217, r1218, r1219, r1220, r1221, r1222, r1223].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part4 : [r1224, r1225, r1226, r1227, r1228, r1229, r1230, r1231, r1232].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part5 : [r1233, r1234, r1235, r1236, r1237, r1238, r1239, r1240, r1241].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part6 : [r1242, r1243, r1244, r1245, r1246, r1247, r1248, r1249, r1250].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part7 : [r1251, r1252, r1253, r1254, r1255, r1256, r1257, r1258, r1259].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part8 : [r1260, r1261, r1262, r1263, r1264, r1265, r1266, r1267, r1268].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part9 : [r1269, r1270, r1271, r1272, r1273, r1274, r1275, r1276, r1277].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part10 : [r1278, r1279, r1280, r1281, r1282, r1283, r1284, r1285, r1286].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe11Part11 : [r1287, r1288, r1289, r1290, r1291, r1292, r1293, r1294, r1295].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe11Part : [r1188, r1189, r1190, r1191, r1192, r1193, r1194, r1195, r1196, r1197, r1198, r1199, r1200, r1201, r1202, r1203, r1204, r1205, r1206, r1207, r1208, r1209, r1210, r1211, r1212, r1213, r1214, r1215, r1216, r1217, r1218, r1219, r1220, r1221, r1222, r1223, r1224, r1225, r1226, r1227, r1228, r1229, r1230, r1231, r1232, r1233, r1234, r1235, r1236, r1237, r1238, r1239, r1240, r1241, r1242, r1243, r1244, r1245, r1246, r1247, r1248, r1249, r1250, r1251, r1252, r1253, r1254, r1255, r1256, r1257, r1258, r1259, r1260, r1261, r1262, r1263, r1264, r1265, r1266, r1267, r1268, r1269, r1270, r1271, r1272, r1273, r1274, r1275, r1276, r1277, r1278, r1279, r1280, r1281, r1282, r1283, r1284, r1285, r1286, r1287, r1288, r1289, r1290, r1291, r1292, r1293, r1294, r1295].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe11Part0 (joinAll safe11Part1 (joinAll safe11Part2 (joinAll safe11Part3 (joinAll safe11Part4 (joinAll safe11Part5 (joinAll safe11Part6 (joinAll safe11Part7 (joinAll safe11Part8 (joinAll safe11Part9 (joinAll safe11Part10 safe11Part11)))))))))))

end Walk49.Data
