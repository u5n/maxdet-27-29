import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch114 : walk 29 11 4 [7,8] = true := by decide +kernel
theorem branch020 : walk 26 7 3 [4,5,5,5] = true := by decide +kernel
theorem branch008 : walk 26 9 3 [4,4,4,5] = true := by decide +kernel

end Order27.Four
