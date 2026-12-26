import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch055 : walk 27 6 4 [4,4,6,6] = true := by decide +kernel
theorem branch024 : walk 28 16 3 [4,6] = true := by decide +kernel
theorem branch110 : walk 28 12 3 [6,8] = true := by decide +kernel

end Order27.Four
