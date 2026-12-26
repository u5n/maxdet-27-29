import Cover.Census
import Cover.Packets.J006
import Cover.Sheets.H0291
import Cover.Sheets.H0292
import Cover.Sheets.H0302
import Cover.Sheets.H0304
import Cover.Sheets.H0305
import Cover.Sheets.H0309
import Cover.Sheets.H0310
import Cover.Sheets.H0311
import Cover.Sheets.H0312
import Cover.Sheets.H0313
import Cover.Sheets.H0314
import Cover.Sheets.H0316
import Cover.Sheets.H0317
import Cover.Sheets.H0318
import Cover.Sheets.H0319
import Cover.Sheets.H0320
import Cover.Sheets.H0323
import Cover.Sheets.H0324
import Cover.Sheets.H0329
import Cover.Sheets.H0330
import Cover.Sheets.H0334

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0291 : p0291.census s0291 1 1 1 = true := by decide +kernel
theorem end0291 : p0291.tail s0291 = true := by decide +kernel
theorem ready0292 : p0292.census s0292 9 1 9 = true := by decide +kernel
theorem end0292 : p0292.tail s0292 = true := by decide +kernel
theorem ready0302 : p0302.census s0302 444 51 3917 = true := by decide +kernel
theorem ready0304 : p0304.census s0304 0 0 0 = true := by decide +kernel
theorem end0304 : p0304.tail s0304 = true := by decide +kernel
theorem ready0305 : p0305.census s0305 103 3 106 = true := by decide +kernel
theorem end0305 : p0305.tail s0305 = true := by decide +kernel
theorem ready0309 : p0309.census s0309 56 11 586 = true := by decide +kernel
theorem ready0310 : p0310.census s0310 14 11 92 = true := by decide +kernel
theorem end0310 : p0310.tail s0310 = true := by decide +kernel
theorem ready0311 : p0311.census s0311 0 0 0 = true := by decide +kernel
theorem end0311 : p0311.tail s0311 = true := by decide +kernel
theorem ready0312 : p0312.census s0312 44 2 49 = true := by decide +kernel
theorem end0312 : p0312.tail s0312 = true := by decide +kernel
theorem ready0313 : p0313.census s0313 0 0 0 = true := by decide +kernel
theorem end0313 : p0313.tail s0313 = true := by decide +kernel
theorem ready0314 : p0314.census s0314 91 9 151 = true := by decide +kernel
theorem ready0316 : p0316.census s0316 91 2 92 = true := by decide +kernel
theorem end0316 : p0316.tail s0316 = true := by decide +kernel
theorem ready0317 : p0317.census s0317 3 2 6 = true := by decide +kernel
theorem end0317 : p0317.tail s0317 = true := by decide +kernel
theorem ready0318 : p0318.census s0318 1 1 1 = true := by decide +kernel
theorem end0318 : p0318.tail s0318 = true := by decide +kernel
theorem ready0319 : p0319.census s0319 2 2 4 = true := by decide +kernel
theorem end0319 : p0319.tail s0319 = true := by decide +kernel
theorem ready0320 : p0320.census s0320 162 2 324 = true := by decide +kernel
theorem ready0323 : p0323.census s0323 0 0 0 = true := by decide +kernel
theorem end0323 : p0323.tail s0323 = true := by decide +kernel
theorem ready0324 : p0324.census s0324 5 5 25 = true := by decide +kernel
theorem end0324 : p0324.tail s0324 = true := by decide +kernel
theorem ready0329 : p0329.census s0329 3 1 3 = true := by decide +kernel
theorem end0329 : p0329.tail s0329 = true := by decide +kernel
theorem ready0330 : p0330.census s0330 0 0 0 = true := by decide +kernel
theorem end0330 : p0330.tail s0330 = true := by decide +kernel
theorem ready0334 : p0334.census s0334 2 2 4 = true := by decide +kernel
theorem end0334 : p0334.tail s0334 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
