import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch085 : walk 25 6 2 [3,4,6,7] = true := by decide +kernel
theorem branch017 : walk 24 2 3 [3,3,4,4,5,5] = true := by decide +kernel
theorem branch095 : walk 28 8 4 [4,7,7] = true := by decide +kernel
theorem branch087 : walk 27 5 4 [4,4,6,7] = true := by decide +kernel

end Order27.Four
