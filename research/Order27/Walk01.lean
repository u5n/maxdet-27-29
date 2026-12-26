import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch100 : walk 28 14 3 [4,8] = true := by decide +kernel
theorem branch104 : walk 27 10 3 [3,5,8] = true := by decide +kernel
theorem branch002 : walk 29 18 4 [4,4] = true := by decide +kernel

end Order27.Four
