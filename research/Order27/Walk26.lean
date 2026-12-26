import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch006 : walk 25 10 2 [3,4,4,5] = true := by decide +kernel
theorem branch103 : walk 27 13 2 [5,8] = true := by decide +kernel
theorem branch133 : walk 33 8 8 [8,10] = true := by decide +kernel
theorem branch068 : walk 27 14 2 [5,7] = true := by decide +kernel
theorem branch098 : walk 31 5 7 [7,7,7] = true := by decide +kernel
theorem branch011 : walk 26 12 2 [4,5,5] = true := by decide +kernel
theorem branch027 : walk 27 15 2 [5,6] = true := by decide +kernel
theorem branch063 : walk 27 15 2 [4,7] = true := by decide +kernel

end Order27.Four
