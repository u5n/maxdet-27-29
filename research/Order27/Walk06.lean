import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch125 : walk 31 11 6 [6,9] = true := by decide +kernel
theorem branch019 : walk 27 11 3 [5,5,5] = true := by decide +kernel
theorem branch058 : walk 26 5 3 [4,5,6,6] = true := by decide +kernel

end Order27.Four
