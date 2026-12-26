import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch093 : walk 30 7 6 [6,6,7] = true := by decide +kernel
theorem branch013 : walk 24 6 2 [3,3,4,5,5] = true := by decide +kernel
theorem branch112 : walk 29 7 5 [5,6,8] = true := by decide +kernel
theorem branch014 : walk 24 3 3 [3,3,3,4,5,5] = true := by decide +kernel
theorem branch106 : walk 25 6 2 [3,4,5,8] = true := by decide +kernel

end Order27.Four
