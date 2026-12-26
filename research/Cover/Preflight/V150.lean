import Cover.DirectCorrect
import Cover.Packets.J150
import Cover.Sheets.H7200
import Cover.Sheets.H7201
import Cover.Sheets.H7203
import Cover.Sheets.H7205
import Cover.Sheets.H7206
import Cover.Sheets.H7207
import Cover.Sheets.H7209
import Cover.Sheets.H7211
import Cover.Sheets.H7212
import Cover.Sheets.H7214
import Cover.Sheets.H7215
import Cover.Sheets.H7216
import Cover.Sheets.H7217
import Cover.Sheets.H7218
import Cover.Sheets.H7219
import Cover.Sheets.H7221
import Cover.Sheets.H7222
import Cover.Sheets.H7223
import Cover.Sheets.H7225
import Cover.Sheets.H7227
import Cover.Sheets.H7228
import Cover.Sheets.H7230
import Cover.Sheets.H7232
import Cover.Sheets.H7236
import Cover.Sheets.H7237
import Cover.Sheets.H7238
import Cover.Sheets.H7240
import Cover.Sheets.H7241
import Cover.Sheets.H7243
import Cover.Sheets.H7244
import Cover.Sheets.H7245
import Cover.Sheets.H7247

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready7200 : p7200.census s7200 40 4 51 = true := by apply Direct.header; decide +kernel
theorem end7200 : p7200.tail s7200 = true := by apply Direct.footer; decide +kernel
theorem ready7201 : p7201.census s7201 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end7201 : p7201.tail s7201 = true := by apply Direct.footer; decide +kernel
theorem ready7202 : p7202.census s7202 23 8 128 = true := by apply Direct.header; decide +kernel
theorem end7202 : p7202.tail s7202 = true := by apply Direct.footer; decide +kernel
theorem ready7203 : p7203.census s7203 21 5 49 = true := by apply Direct.header; decide +kernel
theorem end7203 : p7203.tail s7203 = true := by apply Direct.footer; decide +kernel
theorem ready7204 : p7204.census s7204 18 5 57 = true := by apply Direct.header; decide +kernel
theorem end7204 : p7204.tail s7204 = true := by apply Direct.footer; decide +kernel
theorem ready7205 : p7205.census s7205 2 2 3 = true := by apply Direct.header; decide +kernel
theorem end7205 : p7205.tail s7205 = true := by apply Direct.footer; decide +kernel
theorem ready7206 : p7206.census s7206 205 31 1702 = true := by apply Direct.header; decide +kernel
theorem ready7207 : p7207.census s7207 5 2 10 = true := by apply Direct.header; decide +kernel
theorem end7207 : p7207.tail s7207 = true := by apply Direct.footer; decide +kernel
theorem ready7208 : p7208.census s7208 31 10 166 = true := by apply Direct.header; decide +kernel
theorem ready7209 : p7209.census s7209 9 5 22 = true := by apply Direct.header; decide +kernel
theorem end7209 : p7209.tail s7209 = true := by apply Direct.footer; decide +kernel
theorem ready7210 : p7210.census s7210 2 1 2 = true := by apply Direct.header; decide +kernel
theorem end7210 : p7210.tail s7210 = true := by apply Direct.footer; decide +kernel
theorem ready7211 : p7211.census s7211 204 26 1680 = true := by apply Direct.header; decide +kernel
theorem ready7212 : p7212.census s7212 11 9 59 = true := by apply Direct.header; decide +kernel
theorem end7212 : p7212.tail s7212 = true := by apply Direct.footer; decide +kernel
theorem ready7214 : p7214.census s7214 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7214 : p7214.tail s7214 = true := by apply Direct.footer; decide +kernel
theorem ready7215 : p7215.census s7215 174 24 948 = true := by apply Direct.header; decide +kernel
theorem ready7216 : p7216.census s7216 166 24 884 = true := by apply Direct.header; decide +kernel
theorem ready7217 : p7217.census s7217 500 77 10717 = true := by apply Direct.header; decide +kernel
theorem ready7218 : p7218.census s7218 60 15 367 = true := by apply Direct.header; decide +kernel
theorem ready7219 : p7219.census s7219 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7219 : p7219.tail s7219 = true := by apply Direct.footer; decide +kernel
theorem ready7220 : p7220.census s7220 26 7 57 = true := by apply Direct.header; decide +kernel
theorem end7220 : p7220.tail s7220 = true := by apply Direct.footer; decide +kernel
theorem ready7221 : p7221.census s7221 1029 49 7342 = true := by apply Direct.header; decide +kernel
theorem ready7222 : p7222.census s7222 296 36 2676 = true := by apply Direct.header; decide +kernel
theorem ready7223 : p7223.census s7223 16 10 88 = true := by apply Direct.header; decide +kernel
theorem end7223 : p7223.tail s7223 = true := by apply Direct.footer; decide +kernel
theorem ready7224 : p7224.census s7224 6 2 9 = true := by apply Direct.header; decide +kernel
theorem end7224 : p7224.tail s7224 = true := by apply Direct.footer; decide +kernel
theorem ready7225 : p7225.census s7225 153 25 756 = true := by apply Direct.header; decide +kernel
theorem ready7226 : p7226.census s7226 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7226 : p7226.tail s7226 = true := by apply Direct.footer; decide +kernel
theorem ready7227 : p7227.census s7227 73 16 277 = true := by apply Direct.header; decide +kernel
theorem ready7228 : p7228.census s7228 97 11 343 = true := by apply Direct.header; decide +kernel
theorem ready7229 : p7229.census s7229 2 1 2 = true := by apply Direct.header; decide +kernel
theorem end7229 : p7229.tail s7229 = true := by apply Direct.footer; decide +kernel
theorem ready7230 : p7230.census s7230 79 16 307 = true := by apply Direct.header; decide +kernel
theorem ready7231 : p7231.census s7231 71 6 111 = true := by apply Direct.header; decide +kernel
theorem end7231 : p7231.tail s7231 = true := by apply Direct.footer; decide +kernel
theorem ready7232 : p7232.census s7232 49 8 147 = true := by apply Direct.header; decide +kernel
theorem end7232 : p7232.tail s7232 = true := by apply Direct.footer; decide +kernel
theorem ready7233 : p7233.census s7233 92 13 298 = true := by apply Direct.header; decide +kernel
theorem ready7236 : p7236.census s7236 0 0 0 = true := by apply Direct.header; decide +kernel
theorem end7236 : p7236.tail s7236 = true := by apply Direct.footer; decide +kernel
theorem ready7237 : p7237.census s7237 41 28 642 = true := by apply Direct.header; decide +kernel
theorem ready7238 : p7238.census s7238 19 10 114 = true := by apply Direct.header; decide +kernel
theorem end7238 : p7238.tail s7238 = true := by apply Direct.footer; decide +kernel
theorem ready7239 : p7239.census s7239 1 1 1 = true := by apply Direct.header; decide +kernel
theorem end7239 : p7239.tail s7239 = true := by apply Direct.footer; decide +kernel
theorem ready7240 : p7240.census s7240 276 39 2944 = true := by apply Direct.header; decide +kernel
theorem ready7241 : p7241.census s7241 31 19 329 = true := by apply Direct.header; decide +kernel
theorem ready7242 : p7242.census s7242 17 4 56 = true := by apply Direct.header; decide +kernel
theorem end7242 : p7242.tail s7242 = true := by apply Direct.footer; decide +kernel
theorem ready7243 : p7243.census s7243 28 16 252 = true := by apply Direct.header; decide +kernel
theorem ready7244 : p7244.census s7244 342 31 2310 = true := by apply Direct.header; decide +kernel
theorem ready7245 : p7245.census s7245 33 14 243 = true := by apply Direct.header; decide +kernel
theorem ready7246 : p7246.census s7246 31 15 242 = true := by apply Direct.header; decide +kernel
theorem ready7247 : p7247.census s7247 169 35 1600 = true := by apply Direct.header; decide +kernel

end Upper29.Cover.Ends.Fast
