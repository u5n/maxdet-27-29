import Cover.FreeTheory
import Cover.Pool

namespace Upper29.Cover.Ends
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem free008_clear : Cleared free008 :=
  verified_clear 192 (by decide +kernel)

end Upper29.Cover.Ends
