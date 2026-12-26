import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch081 : walk 28 4 5 [5,5,5,7] = true := by decide +kernel
theorem branch022 : walk 28 6 5 [5,5,5,5] = true := by decide +kernel
theorem branch029 : walk 25 9 2 [3,3,5,6] = true := by decide +kernel
theorem branch097 : walk 30 6 6 [6,7,7] = true := by decide +kernel
theorem branch060 : walk 28 4 5 [5,5,6,6] = true := by decide +kernel
theorem branch113 : walk 30 6 6 [6,6,8] = true := by decide +kernel
theorem branch092 : walk 28 3 5 [5,5,6,7] = true := by decide +kernel
theorem branch127 : walk 33 9 8 [8,9] = true := by decide +kernel

end Order27.Four
