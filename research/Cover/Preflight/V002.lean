import Cover.Census
import Cover.Packets.J002
import Cover.Sheets.H0096
import Cover.Sheets.H0110
import Cover.Sheets.H0112
import Cover.Sheets.H0124
import Cover.Sheets.H0128
import Cover.Sheets.H0129
import Cover.Sheets.H0139

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0096 : p0096.census s0096 4 1 4 = true := by decide +kernel
theorem end0096 : p0096.tail s0096 = true := by decide +kernel
theorem ready0111 : p0111.census s0111 1 1 1 = true := by decide +kernel
theorem end0111 : p0111.tail s0111 = true := by decide +kernel
theorem ready0112 : p0112.census s0112 0 0 0 = true := by decide +kernel
theorem end0112 : p0112.tail s0112 = true := by decide +kernel
theorem ready0124 : p0124.census s0124 1 1 1 = true := by decide +kernel
theorem end0124 : p0124.tail s0124 = true := by decide +kernel
theorem ready0128 : p0128.census s0128 1 1 1 = true := by decide +kernel
theorem end0128 : p0128.tail s0128 = true := by decide +kernel
theorem ready0129 : p0129.census s0129 12 8 64 = true := by decide +kernel
theorem end0129 : p0129.tail s0129 = true := by decide +kernel
theorem ready0139 : p0139.census s0139 8 8 64 = true := by decide +kernel
theorem end0139 : p0139.tail s0139 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
