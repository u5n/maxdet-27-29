import Order27.DuoTable

namespace Order27.Duo

set_option maxHeartbeats 1000000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem leaf028 : survey table 26 10 3 [4,5,6] = true := by decide +kernel
theorem leaf032 : survey table 27 4 5 [5,5,5,6] = true := by decide +kernel
theorem leaf004 : survey table 25 9 3 [4,4,4,4] = true := by decide +kernel
theorem leaf008 : survey table 26 12 3 [4,4,5] = true := by decide +kernel
theorem leaf013 : survey table 26 11 3 [4,5,5] = true := by decide +kernel
theorem leaf009 : survey table 25 8 3 [4,4,4,5] = true := by decide +kernel
theorem leaf018 : survey table 24 6 2 [4,5,5,5] = true := by decide +kernel
theorem leaf036 : survey table 30 12 6 [6,7] = true := by decide +kernel
theorem leaf023 : survey table 27 15 3 [4,6] = true := by decide +kernel
theorem leaf024 : survey table 26 11 3 [4,4,6] = true := by decide +kernel
theorem leaf027 : survey table 27 14 3 [5,6] = true := by decide +kernel
theorem leaf038 : survey table 33 17 8 [8] = true := by decide +kernel

end Order27.Duo
