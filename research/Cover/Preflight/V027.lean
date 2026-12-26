import Cover.Census
import Cover.Packets.J027
import Cover.Sheets.H1295
import Cover.Sheets.H1297
import Cover.Sheets.H1299
import Cover.Sheets.H1308
import Cover.Sheets.H1311
import Cover.Sheets.H1314
import Cover.Sheets.H1316
import Cover.Sheets.H1319
import Cover.Sheets.H1321
import Cover.Sheets.H1323
import Cover.Sheets.H1326
import Cover.Sheets.H1331
import Cover.Sheets.H1333
import Cover.Sheets.H1337
import Cover.Sheets.H1339

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready1296 : p1296.census s1296 2 2 4 = true := by decide +kernel
theorem end1296 : p1296.tail s1296 = true := by decide +kernel
theorem ready1297 : p1297.census s1297 20 2 40 = true := by decide +kernel
theorem end1297 : p1297.tail s1297 = true := by decide +kernel
theorem ready1298 : p1298.census s1298 5 2 10 = true := by decide +kernel
theorem end1298 : p1298.tail s1298 = true := by decide +kernel
theorem ready1299 : p1299.census s1299 1 1 1 = true := by decide +kernel
theorem end1299 : p1299.tail s1299 = true := by decide +kernel
theorem ready1308 : p1308.census s1308 1 1 1 = true := by decide +kernel
theorem end1308 : p1308.tail s1308 = true := by decide +kernel
theorem ready1312 : p1312.census s1312 0 0 0 = true := by decide +kernel
theorem end1312 : p1312.tail s1312 = true := by decide +kernel
theorem ready1314 : p1314.census s1314 2 2 4 = true := by decide +kernel
theorem end1314 : p1314.tail s1314 = true := by decide +kernel
theorem ready1315 : p1315.census s1315 3 2 6 = true := by decide +kernel
theorem end1315 : p1315.tail s1315 = true := by decide +kernel
theorem ready1316 : p1316.census s1316 0 0 0 = true := by decide +kernel
theorem end1316 : p1316.tail s1316 = true := by decide +kernel
theorem ready1318 : p1318.census s1318 2 1 2 = true := by decide +kernel
theorem end1318 : p1318.tail s1318 = true := by decide +kernel
theorem ready1320 : p1320.census s1320 1 1 1 = true := by decide +kernel
theorem end1320 : p1320.tail s1320 = true := by decide +kernel
theorem ready1321 : p1321.census s1321 7 5 18 = true := by decide +kernel
theorem end1321 : p1321.tail s1321 = true := by decide +kernel
theorem ready1322 : p1322.census s1322 0 0 0 = true := by decide +kernel
theorem end1322 : p1322.tail s1322 = true := by decide +kernel
theorem ready1323 : p1323.census s1323 1 1 1 = true := by decide +kernel
theorem end1323 : p1323.tail s1323 = true := by decide +kernel
theorem ready1327 : p1327.census s1327 0 0 0 = true := by decide +kernel
theorem end1327 : p1327.tail s1327 = true := by decide +kernel
theorem ready1332 : p1332.census s1332 3 3 7 = true := by decide +kernel
theorem end1332 : p1332.tail s1332 = true := by decide +kernel
theorem ready1333 : p1333.census s1333 3 3 6 = true := by decide +kernel
theorem end1333 : p1333.tail s1333 = true := by decide +kernel
theorem ready1338 : p1338.census s1338 0 0 0 = true := by decide +kernel
theorem end1338 : p1338.tail s1338 = true := by decide +kernel
theorem ready1339 : p1339.census s1339 1 1 1 = true := by decide +kernel
theorem end1339 : p1339.tail s1339 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
