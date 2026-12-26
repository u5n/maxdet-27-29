import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf007 : survey table 27 16 3 [4,5] = true := by decide +kernel
theorem leaf045 : survey table 40 10 15 [15] = true := by decide +kernel
theorem leaf046 : survey table 41 9 16 [16] = true := by decide +kernel
theorem leaf003 : survey table 26 13 3 [4,4,4] = true := by decide +kernel
theorem leaf047 : survey table 42 8 17 [17] = true := by decide +kernel
theorem leaf048 : survey table 43 7 18 [18] = true := by decide +kernel
theorem leaf049 : survey table 44 6 19 [19] = true := by decide +kernel
theorem leaf050 : survey table 45 5 20 [20] = true := by decide +kernel
theorem leaf051 : survey table 46 4 21 [21] = true := by decide +kernel
theorem leaf052 : survey table 47 3 22 [22] = true := by decide +kernel
theorem leaf053 : survey table 48 2 23 [23] = true := by decide +kernel
theorem leaf054 : survey table 49 1 24 [24] = true := by decide +kernel

end Order27.Duo
