import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe12Part0 : [r1296, r1297, r1298, r1299, r1300, r1301, r1302, r1303, r1304].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part1 : [r1305, r1306, r1307, r1308, r1309, r1310, r1311, r1312, r1313].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part2 : [r1314, r1315, r1316, r1317, r1318, r1319, r1320, r1321, r1322].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part3 : [r1323, r1324, r1325, r1326, r1327, r1328, r1329, r1330, r1331].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part4 : [r1332, r1333, r1334, r1335, r1336, r1337, r1338, r1339, r1340].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part5 : [r1341, r1342, r1343, r1344, r1345, r1346, r1347, r1348, r1349].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part6 : [r1350, r1351, r1352, r1353, r1354, r1355, r1356, r1357, r1358].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part7 : [r1359, r1360, r1361, r1362, r1363, r1364, r1365, r1366, r1367].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part8 : [r1368, r1369, r1370, r1371, r1372, r1373, r1374, r1375, r1376].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part9 : [r1377, r1378, r1379, r1380, r1381, r1382, r1383, r1384, r1385].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part10 : [r1386, r1387, r1388, r1389, r1390, r1391, r1392, r1393, r1394].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe12Part11 : [r1395, r1396, r1397, r1398, r1399, r1400, r1401, r1402, r1403].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe12Part : [r1296, r1297, r1298, r1299, r1300, r1301, r1302, r1303, r1304, r1305, r1306, r1307, r1308, r1309, r1310, r1311, r1312, r1313, r1314, r1315, r1316, r1317, r1318, r1319, r1320, r1321, r1322, r1323, r1324, r1325, r1326, r1327, r1328, r1329, r1330, r1331, r1332, r1333, r1334, r1335, r1336, r1337, r1338, r1339, r1340, r1341, r1342, r1343, r1344, r1345, r1346, r1347, r1348, r1349, r1350, r1351, r1352, r1353, r1354, r1355, r1356, r1357, r1358, r1359, r1360, r1361, r1362, r1363, r1364, r1365, r1366, r1367, r1368, r1369, r1370, r1371, r1372, r1373, r1374, r1375, r1376, r1377, r1378, r1379, r1380, r1381, r1382, r1383, r1384, r1385, r1386, r1387, r1388, r1389, r1390, r1391, r1392, r1393, r1394, r1395, r1396, r1397, r1398, r1399, r1400, r1401, r1402, r1403].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe12Part0 (joinAll safe12Part1 (joinAll safe12Part2 (joinAll safe12Part3 (joinAll safe12Part4 (joinAll safe12Part5 (joinAll safe12Part6 (joinAll safe12Part7 (joinAll safe12Part8 (joinAll safe12Part9 (joinAll safe12Part10 safe12Part11)))))))))))

end Walk49.Data
