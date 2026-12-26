import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch009 : walk 26 5 4 [4,4,4,4,5] = true := by decide +kernel
theorem branch010 : walk 28 16 3 [5,5] = true := by decide +kernel
theorem branch102 : walk 27 6 4 [4,4,4,8] = true := by decide +kernel
theorem branch038 : walk 22 2 1 [2,3,4,4,5,6] = true := by decide +kernel

end Order27.Four
