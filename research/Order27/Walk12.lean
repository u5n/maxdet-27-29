import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch091 : walk 27 4 4 [4,5,6,7] = true := by decide +kernel
theorem branch030 : walk 24 6 2 [3,3,3,5,6] = true := by decide +kernel
theorem branch123 : walk 28 8 4 [4,5,9] = true := by decide +kernel
theorem branch136 : walk 37 15 11 [11] = true := by decide +kernel

end Order27.Four
