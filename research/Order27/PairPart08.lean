import Order27.PairTable

namespace Order27.PairBound

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf028 : survey table 26 10 3 [4,5,6] = true := by decide +kernel
theorem leaf004 : survey table 25 8 3 [4,4,4,5] = true := by decide +kernel
theorem leaf042 : survey table 33 17 8 [8] = true := by decide +kernel
theorem leaf020 : survey table 25 1 4 [4,5,5,5,5] = true := by decide +kernel
theorem leaf040 : survey table 30 12 6 [6,7] = true := by decide +kernel
theorem leaf008 : survey table 26 11 3 [4,5,5] = true := by decide +kernel
theorem leaf037 : survey table 29 7 6 [6,6,6] = true := by decide +kernel
theorem leaf021 : survey table 26 0 5 [5,5,5,5,5] = true := by decide +kernel
theorem leaf043 : survey table 34 16 9 [9] = true := by decide +kernel
theorem leaf024 : survey table 26 11 3 [4,4,6] = true := by decide +kernel
theorem leaf044 : survey table 35 15 10 [10] = true := by decide +kernel
theorem leaf045 : survey table 36 14 11 [11] = true := by decide +kernel

end Order27.PairBound
