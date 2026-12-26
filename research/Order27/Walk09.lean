import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch129 : walk 30 16 4 [10] = true := by decide +kernel
theorem branch067 : walk 27 7 4 [4,4,4,7] = true := by decide +kernel
theorem branch101 : walk 27 10 3 [4,4,8] = true := by decide +kernel

end Order27.Four
