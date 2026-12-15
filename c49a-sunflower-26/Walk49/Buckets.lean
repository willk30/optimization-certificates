import Index
import Routing
namespace Walk49.Data
open Fast C49aSunflower.CoreMasks
set_option maxHeartbeats 190000000
set_option maxRecDepth 40000

theorem sources : srcFields.all (check srcFields beginOK) = true := by decide +kernel
theorem targets : dstFields.all (check dstFields endRisk) = true := by decide +kernel
theorem lows : loFields.all (check loFields flowerMask) = true := by decide +kernel
end Walk49.Data
