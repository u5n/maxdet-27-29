import Cover.Census
import Cover.Packets.J005
import Cover.Sheets.H0242
import Cover.Sheets.H0247
import Cover.Sheets.H0248
import Cover.Sheets.H0251
import Cover.Sheets.H0252
import Cover.Sheets.H0257
import Cover.Sheets.H0259
import Cover.Sheets.H0261
import Cover.Sheets.H0266
import Cover.Sheets.H0268
import Cover.Sheets.H0270
import Cover.Sheets.H0271
import Cover.Sheets.H0273
import Cover.Sheets.H0275
import Cover.Sheets.H0283

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0242 : p0242.census s0242 94 64 3976 = true := by decide +kernel
theorem ready0247 : p0247.census s0247 18 12 144 = true := by decide +kernel
theorem end0247 : p0247.tail s0247 = true := by decide +kernel
theorem ready0248 : p0248.census s0248 4 4 16 = true := by decide +kernel
theorem end0248 : p0248.tail s0248 = true := by decide +kernel
theorem ready0251 : p0251.census s0251 0 0 0 = true := by decide +kernel
theorem end0251 : p0251.tail s0251 = true := by decide +kernel
theorem ready0253 : p0253.census s0253 28 18 440 = true := by decide +kernel
theorem ready0258 : p0258.census s0258 10 4 40 = true := by decide +kernel
theorem end0258 : p0258.tail s0258 = true := by decide +kernel
theorem ready0259 : p0259.census s0259 131 1 131 = true := by decide +kernel
theorem end0259 : p0259.tail s0259 = true := by decide +kernel
theorem ready0261 : p0261.census s0261 0 0 0 = true := by decide +kernel
theorem end0261 : p0261.tail s0261 = true := by decide +kernel
theorem ready0266 : p0266.census s0266 6 6 36 = true := by decide +kernel
theorem end0266 : p0266.tail s0266 = true := by decide +kernel
theorem ready0268 : p0268.census s0268 0 0 0 = true := by decide +kernel
theorem end0268 : p0268.tail s0268 = true := by decide +kernel
theorem ready0270 : p0270.census s0270 0 0 0 = true := by decide +kernel
theorem end0270 : p0270.tail s0270 = true := by decide +kernel
theorem ready0271 : p0271.census s0271 0 0 0 = true := by decide +kernel
theorem end0271 : p0271.tail s0271 = true := by decide +kernel
theorem ready0273 : p0273.census s0273 0 0 0 = true := by decide +kernel
theorem end0273 : p0273.tail s0273 = true := by decide +kernel
theorem ready0274 : p0274.census s0274 6 6 36 = true := by decide +kernel
theorem end0274 : p0274.tail s0274 = true := by decide +kernel
theorem ready0275 : p0275.census s0275 0 0 0 = true := by decide +kernel
theorem end0275 : p0275.tail s0275 = true := by decide +kernel
theorem ready0283 : p0283.census s0283 8 8 64 = true := by decide +kernel
theorem end0283 : p0283.tail s0283 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
