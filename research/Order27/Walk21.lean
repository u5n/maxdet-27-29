import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch035 : walk 24 2 3 [3,3,3,4,5,6] = true := by decide +kernel
theorem branch090 : walk 25 2 3 [3,3,5,6,7] = true := by decide +kernel
theorem branch021 : walk 26 3 4 [4,4,5,5,5] = true := by decide +kernel
theorem branch043 : walk 25 7 2 [3,5,5,6] = true := by decide +kernel
theorem branch118 : walk 33 10 8 [8,8] = true := by decide +kernel
theorem branch077 : walk 26 2 4 [4,4,4,5,7] = true := by decide +kernel
theorem branch086 : walk 25 3 3 [3,3,4,6,7] = true := by decide +kernel

end Order27.Four
