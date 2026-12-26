import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf031 : survey table 25 2 4 [4,4,4,5,6] = true := by decide +kernel
theorem leaf034 : survey table 27 4 5 [5,5,5,6] = true := by decide +kernel
theorem leaf038 : survey table 29 18 4 [7] = true := by decide +kernel
theorem leaf016 : survey table 22 2 1 [4,4,5,5,5] = true := by decide +kernel
theorem leaf025 : survey table 25 7 3 [4,4,4,6] = true := by decide +kernel
theorem leaf029 : survey table 24 6 2 [4,4,5,6] = true := by decide +kernel

end Order27.PairBound
