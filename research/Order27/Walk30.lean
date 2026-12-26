import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch149 : walk 50 2 24 [24] = true := by decide +kernel
theorem branch150 : walk 51 1 25 [25] = true := by decide +kernel
theorem branch151 : walk 52 0 26 [26] = true := by decide +kernel

end Order27.Four
