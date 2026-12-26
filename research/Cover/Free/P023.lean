import Cover.FreeTheory
import Cover.Pool

namespace Upper29.Cover.Ends
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem free023_clear : Cleared free023 :=
  verified_clear 552 (by decide +kernel)

end Upper29.Cover.Ends
