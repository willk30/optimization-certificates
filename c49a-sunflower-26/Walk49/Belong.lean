import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000

theorem unique : (rows.map Row.idx).Nodup := by
  have eq : rows.map Row.idx = List.range 1550 := by decide +kernel
  rw [eq]
  exact List.nodup_range
theorem covers : rows.all (covered cols) = true := by decide +kernel
end Walk49.Data
