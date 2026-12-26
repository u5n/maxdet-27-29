import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf029 : survey table 25 6 3 [4,4,5,6] = true := by decide +kernel
theorem leaf020 : survey table 25 2 4 [4,4,5,5,5] = true := by decide +kernel
theorem leaf034 : survey table 29 18 4 [7] = true := by decide +kernel
theorem leaf014 : survey table 25 7 3 [4,4,5,5] = true := by decide +kernel

end Order27.Duo
