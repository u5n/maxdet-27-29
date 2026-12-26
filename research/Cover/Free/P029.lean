import Cover.FreeTheory
import Cover.Pool

namespace Upper29.Cover.Ends
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem free029_clear : Cleared free029 :=
  verified_clear 696 (by decide +kernel)

end Upper29.Cover.Ends
