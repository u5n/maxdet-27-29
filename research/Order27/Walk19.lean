import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch039 : walk 22 0 2 [2,2,3,4,4,5,6] = true := by decide +kernel
theorem branch054 : walk 25 4 3 [3,3,4,6,6] = true := by decide +kernel
theorem branch119 : walk 29 17 3 [9] = true := by decide +kernel
theorem branch070 : walk 25 8 2 [3,3,5,7] = true := by decide +kernel
theorem branch130 : walk 30 11 5 [5,10] = true := by decide +kernel
theorem branch048 : walk 26 2 4 [4,4,5,5,6] = true := by decide +kernel

end Order27.Four
