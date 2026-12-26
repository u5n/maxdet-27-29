import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch094 : walk 28 12 3 [7,7] = true := by decide +kernel
theorem branch107 : walk 25 3 3 [3,3,4,5,8] = true := by decide +kernel
theorem branch062 : walk 29 19 3 [7] = true := by decide +kernel
theorem branch126 : walk 32 10 7 [7,9] = true := by decide +kernel
theorem branch040 : walk 24 1 3 [3,3,4,4,5,6] = true := by decide +kernel
theorem branch031 : walk 24 3 3 [3,3,3,3,5,6] = true := by decide +kernel

end Order27.Four
