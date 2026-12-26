import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch001 : walk 29 22 3 [4] = true := by decide +kernel
theorem branch116 : walk 30 5 6 [6,7,8] = true := by decide +kernel
theorem branch028 : walk 26 12 2 [3,5,6] = true := by decide +kernel
theorem branch064 : walk 26 12 2 [3,4,7] = true := by decide +kernel
theorem branch082 : walk 27 13 2 [6,7] = true := by decide +kernel
theorem branch000 : walk 30 26 3 [] = true := by decide +kernel
theorem branch050 : walk 27 14 2 [6,6] = true := by decide +kernel
theorem branch128 : walk 34 8 9 [9,9] = true := by decide +kernel

end Order27.Four
