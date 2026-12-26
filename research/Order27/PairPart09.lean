import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf027 : survey table 27 14 3 [5,6] = true := by decide +kernel
theorem leaf046 : survey table 37 13 12 [12] = true := by decide +kernel
theorem leaf007 : survey table 27 15 3 [5,5] = true := by decide +kernel
theorem leaf041 : survey table 31 11 7 [7,7] = true := by decide +kernel
theorem leaf001 : survey table 28 20 3 [5] = true := by decide +kernel
theorem leaf047 : survey table 38 12 13 [13] = true := by decide +kernel
theorem leaf022 : survey table 28 19 3 [6] = true := by decide +kernel
theorem leaf003 : survey table 26 12 3 [4,4,5] = true := by decide +kernel
theorem leaf023 : survey table 27 15 3 [4,6] = true := by decide +kernel
theorem leaf048 : survey table 39 11 14 [14] = true := by decide +kernel
theorem leaf002 : survey table 27 16 3 [4,5] = true := by decide +kernel
theorem leaf049 : survey table 40 10 15 [15] = true := by decide +kernel

end Order27.PairBound
