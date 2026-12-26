import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf033 : survey table 26 5 4 [4,5,5,6] = true := by decide +kernel
theorem leaf018 : survey table 24 5 2 [5,5,5,5] = true := by decide +kernel
theorem leaf006 : survey table 24 0 4 [4,4,4,4,4,5] = true := by decide +kernel

end Order27.PairBound
