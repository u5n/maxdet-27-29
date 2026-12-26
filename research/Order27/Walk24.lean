import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch056 : walk 26 9 2 [5,6,6] = true := by decide +kernel
theorem branch052 : walk 26 10 2 [4,6,6] = true := by decide +kernel
theorem branch069 : walk 26 11 2 [3,5,7] = true := by decide +kernel
theorem branch132 : walk 32 9 7 [7,10] = true := by decide +kernel
theorem branch059 : walk 26 1 4 [4,4,5,6,6] = true := by decide +kernel
theorem branch012 : walk 25 9 2 [3,4,5,5] = true := by decide +kernel
theorem branch032 : walk 26 11 2 [4,5,6] = true := by decide +kernel
theorem branch042 : walk 26 10 2 [5,5,6] = true := by decide +kernel

end Order27.Four
