import Cover.Census
import Cover.Packets.J000
import Cover.Sheets.H0005
import Cover.Sheets.H0007
import Cover.Sheets.H0021
import Cover.Sheets.H0026
import Cover.Sheets.H0028
import Cover.Sheets.H0029
import Cover.Sheets.H0036
import Cover.Sheets.H0037
import Cover.Sheets.H0038
import Cover.Sheets.H0040
import Cover.Sheets.H0042
import Cover.Sheets.H0045
import Cover.Sheets.H0046
import Cover.Sheets.H0047

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0005 : p0005.census s0005 0 0 0 = true := by decide +kernel
theorem ready0007 : p0007.census s0007 0 0 0 = true := by decide +kernel
theorem end0007 : p0007.tail s0007 = true := by decide +kernel
theorem ready0021 : p0021.census s0021 1 1 1 = true := by decide +kernel
theorem ready0026 : p0026.census s0026 1 1 1 = true := by decide +kernel
theorem end0026 : p0026.tail s0026 = true := by decide +kernel
theorem ready0028 : p0028.census s0028 0 0 0 = true := by decide +kernel
theorem end0028 : p0028.tail s0028 = true := by decide +kernel
theorem ready0029 : p0029.census s0029 1 1 1 = true := by decide +kernel
theorem end0029 : p0029.tail s0029 = true := by decide +kernel
theorem ready0036 : p0036.census s0036 2 2 4 = true := by decide +kernel
theorem end0036 : p0036.tail s0036 = true := by decide +kernel
theorem ready0037 : p0037.census s0037 0 0 0 = true := by decide +kernel
theorem end0037 : p0037.tail s0037 = true := by decide +kernel
theorem ready0038 : p0038.census s0038 3 2 6 = true := by decide +kernel
theorem end0038 : p0038.tail s0038 = true := by decide +kernel
theorem ready0040 : p0040.census s0040 2 2 4 = true := by decide +kernel
theorem end0040 : p0040.tail s0040 = true := by decide +kernel
theorem ready0042 : p0042.census s0042 1 1 1 = true := by decide +kernel
theorem end0042 : p0042.tail s0042 = true := by decide +kernel
theorem ready0045 : p0045.census s0045 121 9 399 = true := by decide +kernel
theorem ready0046 : p0046.census s0046 0 0 0 = true := by decide +kernel
theorem end0046 : p0046.tail s0046 = true := by decide +kernel
theorem ready0047 : p0047.census s0047 360 360 97200 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
