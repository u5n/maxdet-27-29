import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf030 : survey table 24 3 3 [3,4,4,5,6] = true := by decide +kernel
theorem leaf035 : survey table 28 13 4 [6,6] = true := by decide +kernel
theorem leaf015 : survey table 23 0 3 [3,3,4,5,5,5] = true := by decide +kernel

end Order27.PairBound
