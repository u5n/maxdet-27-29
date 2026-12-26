import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch071 : walk 25 5 3 [3,3,3,5,7] = true := by decide +kernel
theorem branch066 : walk 27 11 3 [4,4,7] = true := by decide +kernel
theorem branch073 : walk 25 7 2 [3,4,5,7] = true := by decide +kernel

end Order27.Four
