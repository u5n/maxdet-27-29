import Cover.FreeTheory
import Cover.Pool

namespace Upper29.Cover.Ends
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem free012_clear : Cleared free012 :=
  verified_clear 288 (by decide +kernel)

end Upper29.Cover.Ends
