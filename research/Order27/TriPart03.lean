import Order27.TriTable

namespace Order27.Tri

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf040 : survey table 21 0 2 [2,4,4,4,5,5] = true := by decide +kernel

end Order27.Tri
