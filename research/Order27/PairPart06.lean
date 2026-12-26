import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf013 : survey table 24 6 2 [4,5,5,5] = true := by decide +kernel
theorem leaf039 : survey table 29 13 5 [5,7] = true := by decide +kernel
theorem leaf036 : survey table 28 8 5 [5,6,6] = true := by decide +kernel
theorem leaf017 : survey table 22 0 2 [2,4,4,5,5,5] = true := by decide +kernel

end Order27.PairBound
