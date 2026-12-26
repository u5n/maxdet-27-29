import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf011 : survey table 23 0 3 [3,4,4,4,5,5] = true := by decide +kernel
theorem leaf026 : survey table 25 3 4 [4,4,4,4,6] = true := by decide +kernel

end Order27.PairBound
