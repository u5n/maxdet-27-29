import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch138 : walk 39 13 13 [13] = true := by decide +kernel
theorem branch117 : walk 31 4 7 [7,7,8] = true := by decide +kernel
theorem branch139 : walk 40 12 14 [14] = true := by decide +kernel
theorem branch005 : walk 26 13 2 [4,4,5] = true := by decide +kernel
theorem branch072 : walk 26 10 2 [4,5,7] = true := by decide +kernel
theorem branch078 : walk 26 9 2 [5,5,7] = true := by decide +kernel
theorem branch084 : walk 26 9 2 [4,6,7] = true := by decide +kernel
theorem branch105 : walk 26 9 2 [4,5,8] = true := by decide +kernel

end Order27.Four
