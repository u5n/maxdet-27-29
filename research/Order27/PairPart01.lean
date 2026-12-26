import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf000 : survey table 30 25 4 [] = true := by decide +kernel
theorem leaf010 : survey table 23 3 2 [4,4,4,5,5] = true := by decide +kernel

end Order27.PairBound
