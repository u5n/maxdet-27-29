import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch015 : walk 25 8 2 [4,4,5,5] = true := by decide +kernel
theorem branch088 : walk 26 8 2 [5,6,7] = true := by decide +kernel
theorem branch140 : walk 41 11 15 [15] = true := by decide +kernel
theorem branch036 : walk 25 7 2 [4,4,5,6] = true := by decide +kernel
theorem branch045 : walk 25 6 2 [4,5,5,6] = true := by decide +kernel
theorem branch141 : walk 42 10 16 [16] = true := by decide +kernel
theorem branch134 : walk 34 7 9 [9,10] = true := by decide +kernel
theorem branch142 : walk 43 9 17 [17] = true := by decide +kernel

end Order27.Four
