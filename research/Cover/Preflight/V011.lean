import Cover.Census
import Cover.Packets.J011
import Cover.Sheets.H0529
import Cover.Sheets.H0531
import Cover.Sheets.H0542
import Cover.Sheets.H0544
import Cover.Sheets.H0546
import Cover.Sheets.H0552
import Cover.Sheets.H0557
import Cover.Sheets.H0560
import Cover.Sheets.H0566
import Cover.Sheets.H0570
import Cover.Sheets.H0572
import Cover.Sheets.H0573
import Cover.Sheets.H0575

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0529 : p0529.census s0529 1 1 1 = true := by decide +kernel
theorem end0529 : p0529.tail s0529 = true := by decide +kernel
theorem ready0531 : p0531.census s0531 2 2 4 = true := by decide +kernel
theorem end0531 : p0531.tail s0531 = true := by decide +kernel
theorem ready0543 : p0543.census s0543 6 4 24 = true := by decide +kernel
theorem end0543 : p0543.tail s0543 = true := by decide +kernel
theorem ready0544 : p0544.census s0544 1 1 1 = true := by decide +kernel
theorem end0544 : p0544.tail s0544 = true := by decide +kernel
theorem ready0546 : p0546.census s0546 5 5 17 = true := by decide +kernel
theorem end0546 : p0546.tail s0546 = true := by decide +kernel
theorem ready0553 : p0553.census s0553 1 1 1 = true := by decide +kernel
theorem end0553 : p0553.tail s0553 = true := by decide +kernel
theorem ready0554 : p0554.census s0554 0 0 0 = true := by decide +kernel
theorem end0554 : p0554.tail s0554 = true := by decide +kernel
theorem ready0557 : p0557.census s0557 0 0 0 = true := by decide +kernel
theorem end0557 : p0557.tail s0557 = true := by decide +kernel
theorem ready0560 : p0560.census s0560 0 0 0 = true := by decide +kernel
theorem end0560 : p0560.tail s0560 = true := by decide +kernel
theorem ready0566 : p0566.census s0566 2 2 4 = true := by decide +kernel
theorem end0566 : p0566.tail s0566 = true := by decide +kernel
theorem ready0570 : p0570.census s0570 1 1 1 = true := by decide +kernel
theorem end0570 : p0570.tail s0570 = true := by decide +kernel
theorem ready0572 : p0572.census s0572 2 2 3 = true := by decide +kernel
theorem end0572 : p0572.tail s0572 = true := by decide +kernel
theorem ready0573 : p0573.census s0573 1 1 1 = true := by decide +kernel
theorem end0573 : p0573.tail s0573 = true := by decide +kernel
theorem ready0574 : p0574.census s0574 5 5 18 = true := by decide +kernel
theorem end0574 : p0574.tail s0574 = true := by decide +kernel
theorem ready0575 : p0575.census s0575 0 0 0 = true := by decide +kernel
theorem end0575 : p0575.tail s0575 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
