import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch074 : walk 25 4 3 [3,3,4,5,7] = true := by decide +kernel
theorem branch057 : walk 26 6 3 [3,5,6,6] = true := by decide +kernel
theorem branch018 : walk 26 4 4 [4,4,4,5,5] = true := by decide +kernel

end Order27.Four
