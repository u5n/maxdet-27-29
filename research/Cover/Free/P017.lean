import Cover.FreeTheory
import Cover.Pool

namespace Upper29.Cover.Ends
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem free017_clear : Cleared free017 :=
  verified_clear 408 (by decide +kernel)

end Upper29.Cover.Ends
