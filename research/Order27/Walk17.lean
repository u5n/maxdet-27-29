import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch075 : walk 25 6 2 [4,4,5,7] = true := by decide +kernel
theorem branch041 : walk 26 3 4 [4,4,4,5,6] = true := by decide +kernel
theorem branch122 : walk 28 12 3 [5,9] = true := by decide +kernel
theorem branch099 : walk 29 18 3 [8] = true := by decide +kernel
theorem branch034 : walk 24 5 2 [3,3,4,5,6] = true := by decide +kernel

end Order27.Four
