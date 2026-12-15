import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000


private theorem joinAll {α : Type} {xs ys : List α} {f : α → Bool}
    (h : xs.all f = true) (g : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append,h,g]; rfl

private theorem safe13Part0 : [r1404, r1405, r1406, r1407, r1408, r1409, r1410, r1411, r1412].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part1 : [r1413, r1414, r1415, r1416, r1417, r1418, r1419, r1420, r1421].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part2 : [r1422, r1423, r1424, r1425, r1426, r1427, r1428, r1429, r1430].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part3 : [r1431, r1432, r1433, r1434, r1435, r1436, r1437, r1438, r1439].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part4 : [r1440, r1441, r1442, r1443, r1444, r1445, r1446, r1447, r1448].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part5 : [r1449, r1450, r1451, r1452, r1453, r1454, r1455, r1456, r1457].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part6 : [r1458, r1459, r1460, r1461, r1462, r1463, r1464, r1465, r1466].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part7 : [r1467, r1468, r1469, r1470, r1471, r1472, r1473, r1474, r1475].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part8 : [r1476, r1477, r1478, r1479, r1480, r1481, r1482, r1483, r1484].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part9 : [r1485, r1486, r1487, r1488, r1489, r1490, r1491, r1492, r1493].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part10 : [r1494, r1495, r1496, r1497, r1498, r1499, r1500, r1501, r1502].all (fun x => rows.all (test x)) = true := by decide +kernel
private theorem safe13Part11 : [r1503, r1504, r1505, r1506, r1507, r1508, r1509, r1510, r1511].all (fun x => rows.all (test x)) = true := by decide +kernel
theorem safe13Part : [r1404, r1405, r1406, r1407, r1408, r1409, r1410, r1411, r1412, r1413, r1414, r1415, r1416, r1417, r1418, r1419, r1420, r1421, r1422, r1423, r1424, r1425, r1426, r1427, r1428, r1429, r1430, r1431, r1432, r1433, r1434, r1435, r1436, r1437, r1438, r1439, r1440, r1441, r1442, r1443, r1444, r1445, r1446, r1447, r1448, r1449, r1450, r1451, r1452, r1453, r1454, r1455, r1456, r1457, r1458, r1459, r1460, r1461, r1462, r1463, r1464, r1465, r1466, r1467, r1468, r1469, r1470, r1471, r1472, r1473, r1474, r1475, r1476, r1477, r1478, r1479, r1480, r1481, r1482, r1483, r1484, r1485, r1486, r1487, r1488, r1489, r1490, r1491, r1492, r1493, r1494, r1495, r1496, r1497, r1498, r1499, r1500, r1501, r1502, r1503, r1504, r1505, r1506, r1507, r1508, r1509, r1510, r1511].all (fun x => rows.all (test x)) = true := by
  exact (joinAll safe13Part0 (joinAll safe13Part1 (joinAll safe13Part2 (joinAll safe13Part3 (joinAll safe13Part4 (joinAll safe13Part5 (joinAll safe13Part6 (joinAll safe13Part7 (joinAll safe13Part8 (joinAll safe13Part9 (joinAll safe13Part10 safe13Part11)))))))))))

end Walk49.Data
