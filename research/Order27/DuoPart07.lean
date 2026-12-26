import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf039 : survey table 34 16 9 [9] = true := by decide +kernel
theorem leaf040 : survey table 35 15 10 [10] = true := by decide +kernel
theorem leaf041 : survey table 36 14 11 [11] = true := by decide +kernel
theorem leaf000 : survey table 29 25 3 [] = true := by decide +kernel
theorem leaf042 : survey table 37 13 12 [12] = true := by decide +kernel
theorem leaf001 : survey table 28 21 3 [4] = true := by decide +kernel
theorem leaf043 : survey table 38 12 13 [13] = true := by decide +kernel
theorem leaf006 : survey table 28 20 3 [5] = true := by decide +kernel
theorem leaf022 : survey table 28 19 3 [6] = true := by decide +kernel
theorem leaf044 : survey table 39 11 14 [14] = true := by decide +kernel
theorem leaf002 : survey table 27 17 3 [4,4] = true := by decide +kernel
theorem leaf037 : survey table 31 11 7 [7,7] = true := by decide +kernel

end Order27.Duo
