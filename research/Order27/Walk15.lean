import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch061 : walk 30 8 6 [6,6,6] = true := by decide +kernel
theorem branch089 : walk 25 5 2 [3,5,6,7] = true := by decide +kernel
theorem branch108 : walk 27 5 4 [4,4,5,8] = true := by decide +kernel
theorem branch096 : walk 29 7 5 [5,7,7] = true := by decide +kernel

end Order27.Four
