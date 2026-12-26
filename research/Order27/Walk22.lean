import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch049 : walk 28 5 5 [5,5,5,6] = true := by decide +kernel
theorem branch023 : walk 29 20 3 [6] = true := by decide +kernel
theorem branch137 : walk 38 14 12 [12] = true := by decide +kernel
theorem branch131 : walk 31 10 6 [6,10] = true := by decide +kernel
theorem branch124 : walk 29 7 5 [5,5,9] = true := by decide +kernel
theorem branch047 : walk 24 0 3 [3,3,4,5,5,6] = true := by decide +kernel
theorem branch115 : walk 29 6 5 [5,7,8] = true := by decide +kernel
theorem branch003 : walk 29 21 3 [5] = true := by decide +kernel

end Order27.Four
