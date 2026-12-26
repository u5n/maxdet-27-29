import Cover.FreeTheory
import Cover.Pool

namespace Upper29.Cover.Ends
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem free003_clear : Cleared free003 :=
  verified_clear 72 (by decide +kernel)

end Upper29.Cover.Ends
