import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf016 : survey table 23 0 3 [3,4,4,4,5,5] = true := by decide +kernel
theorem leaf026 : survey table 25 3 4 [4,4,4,4,6] = true := by decide +kernel
theorem leaf010 : survey table 24 4 3 [4,4,4,4,5] = true := by decide +kernel

end Order27.Duo
