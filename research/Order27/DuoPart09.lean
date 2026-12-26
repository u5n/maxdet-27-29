import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf055 : survey table 50 0 25 [25] = true := by decide +kernel

end Order27.Duo
