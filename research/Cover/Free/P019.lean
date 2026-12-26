import Cover.FreeTheory
import Cover.Pool

namespace Upper29.Cover.Ends
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem free019_clear : Cleared free019 :=
  verified_clear 456 (by decide +kernel)

end Upper29.Cover.Ends
