import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf031 : survey table 27 9 4 [5,5,6] = true := by decide +kernel
theorem leaf019 : survey table 24 3 3 [3,4,5,5,5] = true := by decide +kernel

end Order27.Duo
