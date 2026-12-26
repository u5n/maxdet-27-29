import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf035 : survey table 29 13 5 [5,7] = true := by decide +kernel
theorem leaf030 : survey table 25 2 4 [4,4,4,5,6] = true := by decide +kernel
theorem leaf017 : survey table 26 10 3 [5,5,5] = true := by decide +kernel
theorem leaf015 : survey table 23 3 2 [4,4,4,5,5] = true := by decide +kernel
theorem leaf025 : survey table 25 7 3 [4,4,4,6] = true := by decide +kernel
theorem leaf012 : survey table 27 15 3 [5,5] = true := by decide +kernel

end Order27.Duo
