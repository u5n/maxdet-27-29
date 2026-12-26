import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch026 : walk 27 8 4 [4,4,4,6] = true := by decide +kernel
theorem branch007 : walk 25 7 3 [3,3,4,4,5] = true := by decide +kernel
theorem branch046 : walk 24 3 2 [3,4,5,5,6] = true := by decide +kernel

end Order27.Four
