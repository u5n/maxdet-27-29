import Order27.TriTable

namespace Order27.Tri

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf049 : survey table 18 0 1 [1,1,1,3,3,5,5,5] = true := by decide +kernel

end Order27.Tri
