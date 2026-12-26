import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch079 : walk 26 6 3 [3,5,5,7] = true := by decide +kernel
theorem branch111 : walk 28 8 4 [4,6,8] = true := by decide +kernel

end Order27.Four
