import Order27.FourWalk

namespace Order27.Four

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem branch143 : walk 44 8 18 [18] = true := by decide +kernel
theorem branch144 : walk 45 7 19 [19] = true := by decide +kernel
theorem branch037 : walk 23 4 1 [3,4,4,5,6] = true := by decide +kernel
theorem branch135 : walk 35 6 10 [10,10] = true := by decide +kernel
theorem branch145 : walk 46 6 20 [20] = true := by decide +kernel
theorem branch146 : walk 47 5 21 [21] = true := by decide +kernel
theorem branch147 : walk 48 4 22 [22] = true := by decide +kernel
theorem branch148 : walk 49 3 23 [23] = true := by decide +kernel

end Order27.Four
