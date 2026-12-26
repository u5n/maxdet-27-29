import Cover.Census
import Cover.Packets.J001
import Cover.Sheets.H0053
import Cover.Sheets.H0058
import Cover.Sheets.H0059
import Cover.Sheets.H0066
import Cover.Sheets.H0073
import Cover.Sheets.H0095

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0053 : p0053.census s0053 0 0 0 = true := by decide +kernel
theorem end0053 : p0053.tail s0053 = true := by decide +kernel
theorem ready0058 : p0058.census s0058 11 1 11 = true := by decide +kernel
theorem end0058 : p0058.tail s0058 = true := by decide +kernel
theorem ready0059 : p0059.census s0059 110 102 7101 = true := by decide +kernel
theorem ready0066 : p0066.census s0066 0 0 0 = true := by decide +kernel
theorem end0066 : p0066.tail s0066 = true := by decide +kernel
theorem ready0073 : p0073.census s0073 0 0 0 = true := by decide +kernel
theorem end0073 : p0073.tail s0073 = true := by decide +kernel
theorem ready0095 : p0095.census s0095 0 0 0 = true := by decide +kernel
theorem end0095 : p0095.tail s0095 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
