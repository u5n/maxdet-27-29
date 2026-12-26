import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf009 : survey table 25 7 3 [4,4,5,5] = true := by decide +kernel
theorem leaf019 : survey table 24 2 3 [3,5,5,5,5] = true := by decide +kernel
theorem leaf005 : survey table 24 4 3 [4,4,4,4,5] = true := by decide +kernel

end Order27.PairBound
