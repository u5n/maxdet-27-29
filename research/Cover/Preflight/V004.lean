import Cover.Census
import Cover.Packets.J004
import Cover.Sheets.H0199
import Cover.Sheets.H0210
import Cover.Sheets.H0212
import Cover.Sheets.H0216
import Cover.Sheets.H0219
import Cover.Sheets.H0222
import Cover.Sheets.H0226
import Cover.Sheets.H0228
import Cover.Sheets.H0239

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0200 : p0200.census s0200 1 1 1 = true := by decide +kernel
theorem end0200 : p0200.tail s0200 = true := by decide +kernel
theorem ready0210 : p0210.census s0210 1 1 1 = true := by decide +kernel
theorem end0210 : p0210.tail s0210 = true := by decide +kernel
theorem ready0212 : p0212.census s0212 1 1 1 = true := by decide +kernel
theorem end0212 : p0212.tail s0212 = true := by decide +kernel
theorem ready0216 : p0216.census s0216 0 0 0 = true := by decide +kernel
theorem end0216 : p0216.tail s0216 = true := by decide +kernel
theorem ready0219 : p0219.census s0219 0 0 0 = true := by decide +kernel
theorem end0219 : p0219.tail s0219 = true := by decide +kernel
theorem ready0222 : p0222.census s0222 1 1 1 = true := by decide +kernel
theorem end0222 : p0222.tail s0222 = true := by decide +kernel
theorem ready0226 : p0226.census s0226 1 1 1 = true := by decide +kernel
theorem end0226 : p0226.tail s0226 = true := by decide +kernel
theorem ready0227 : p0227.census s0227 0 0 0 = true := by decide +kernel
theorem end0227 : p0227.tail s0227 = true := by decide +kernel
theorem ready0229 : p0229.census s0229 1 1 1 = true := by decide +kernel
theorem end0229 : p0229.tail s0229 = true := by decide +kernel
theorem ready0239 : p0239.census s0239 1 1 1 = true := by decide +kernel
theorem end0239 : p0239.tail s0239 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
