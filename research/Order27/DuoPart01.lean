import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf021 : survey table 27 5 5 [5,5,5,5] = true := by decide +kernel
theorem leaf005 : survey table 25 5 4 [4,4,4,4,4] = true := by decide +kernel

end Order27.Duo
