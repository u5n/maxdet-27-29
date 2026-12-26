import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch080 : walk 27 5 4 [4,5,5,7] = true := by decide +kernel
theorem branch065 : walk 26 9 3 [3,3,4,7] = true := by decide +kernel
theorem branch025 : walk 27 12 3 [4,4,6] = true := by decide +kernel

end Order27.Four
