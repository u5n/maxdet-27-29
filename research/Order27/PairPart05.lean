import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf012 : survey table 26 10 3 [5,5,5] = true := by decide +kernel
theorem leaf014 : survey table 23 3 2 [3,4,5,5,5] = true := by decide +kernel
theorem leaf032 : survey table 26 9 3 [5,5,6] = true := by decide +kernel

end Order27.PairBound
