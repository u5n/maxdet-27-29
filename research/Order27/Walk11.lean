import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch076 : walk 25 3 3 [3,4,4,5,7] = true := by decide +kernel
theorem branch016 : walk 24 5 2 [3,4,4,5,5] = true := by decide +kernel
theorem branch109 : walk 29 8 5 [5,5,8] = true := by decide +kernel

end Order27.Four
