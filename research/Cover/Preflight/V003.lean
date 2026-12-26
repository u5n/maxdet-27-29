import Cover.Census
import Cover.Packets.J003
import Cover.Sheets.H0154
import Cover.Sheets.H0158
import Cover.Sheets.H0166
import Cover.Sheets.H0171
import Cover.Sheets.H0173
import Cover.Sheets.H0188

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0154 : p0154.census s0154 0 0 0 = true := by decide +kernel
theorem end0154 : p0154.tail s0154 = true := by decide +kernel
theorem ready0158 : p0158.census s0158 0 0 0 = true := by decide +kernel
theorem end0158 : p0158.tail s0158 = true := by decide +kernel
theorem ready0166 : p0166.census s0166 2 2 4 = true := by decide +kernel
theorem end0166 : p0166.tail s0166 = true := by decide +kernel
theorem ready0171 : p0171.census s0171 145 1 145 = true := by decide +kernel
theorem end0171 : p0171.tail s0171 = true := by decide +kernel
theorem ready0173 : p0173.census s0173 0 0 0 = true := by decide +kernel
theorem end0173 : p0173.tail s0173 = true := by decide +kernel
theorem ready0188 : p0188.census s0188 1 1 1 = true := by decide +kernel
theorem end0188 : p0188.tail s0188 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
