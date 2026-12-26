import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch051 : walk 27 11 3 [3,6,6] = true := by decide +kernel
theorem branch083 : walk 27 10 3 [3,6,7] = true := by decide +kernel
theorem branch044 : walk 25 4 3 [3,3,5,5,6] = true := by decide +kernel

end Order27.Four
