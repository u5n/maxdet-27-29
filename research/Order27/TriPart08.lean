import Order27.TriTable

namespace Order27.Tri

set_option maxHeartbeats 1000000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem leaf085 : survey table 19 0 1 [1,1,4,4,4,4,6] = true := by decide +kernel

end Order27.Tri
