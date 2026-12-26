import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf011 : survey table 24 0 4 [4,4,4,4,4,5] = true := by decide +kernel
theorem leaf033 : survey table 30 13 6 [6,6] = true := by decide +kernel

end Order27.Duo
