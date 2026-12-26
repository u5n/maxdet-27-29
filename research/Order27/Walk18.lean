import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch121 : walk 28 9 4 [4,4,9] = true := by decide +kernel
theorem branch053 : walk 25 7 2 [3,4,6,6] = true := by decide +kernel
theorem branch120 : walk 28 13 3 [4,9] = true := by decide +kernel
theorem branch033 : walk 25 8 2 [3,4,5,6] = true := by decide +kernel
theorem branch004 : walk 28 17 3 [4,5] = true := by decide +kernel

end Order27.Four
