import Cover.Census
import Cover.Packets.J028
import Cover.Sheets.H1355
import Cover.Sheets.H1357
import Cover.Sheets.H1362
import Cover.Sheets.H1369
import Cover.Sheets.H1370
import Cover.Sheets.H1377
import Cover.Sheets.H1379
import Cover.Sheets.H1381
import Cover.Sheets.H1383
import Cover.Sheets.H1386

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready1355 : p1355.census s1355 2 2 4 = true := by decide +kernel
theorem end1355 : p1355.tail s1355 = true := by decide +kernel
theorem ready1356 : p1356.census s1356 3 2 5 = true := by decide +kernel
theorem end1356 : p1356.tail s1356 = true := by decide +kernel
theorem ready1358 : p1358.census s1358 5 5 17 = true := by decide +kernel
theorem end1358 : p1358.tail s1358 = true := by decide +kernel
theorem ready1362 : p1362.census s1362 1 1 1 = true := by decide +kernel
theorem end1362 : p1362.tail s1362 = true := by decide +kernel
theorem ready1369 : p1369.census s1369 0 0 0 = true := by decide +kernel
theorem end1369 : p1369.tail s1369 = true := by decide +kernel
theorem ready1370 : p1370.census s1370 1 1 1 = true := by decide +kernel
theorem end1370 : p1370.tail s1370 = true := by decide +kernel
theorem ready1371 : p1371.census s1371 3 3 9 = true := by decide +kernel
theorem end1371 : p1371.tail s1371 = true := by decide +kernel
theorem ready1377 : p1377.census s1377 0 0 0 = true := by decide +kernel
theorem end1377 : p1377.tail s1377 = true := by decide +kernel
theorem ready1378 : p1378.census s1378 2 2 4 = true := by decide +kernel
theorem end1378 : p1378.tail s1378 = true := by decide +kernel
theorem ready1380 : p1380.census s1380 1 1 1 = true := by decide +kernel
theorem end1380 : p1380.tail s1380 = true := by decide +kernel
theorem ready1381 : p1381.census s1381 0 0 0 = true := by decide +kernel
theorem end1381 : p1381.tail s1381 = true := by decide +kernel
theorem ready1383 : p1383.census s1383 0 0 0 = true := by decide +kernel
theorem end1383 : p1383.tail s1383 = true := by decide +kernel
theorem ready1384 : p1384.census s1384 1 1 1 = true := by decide +kernel
theorem end1384 : p1384.tail s1384 = true := by decide +kernel
theorem ready1386 : p1386.census s1386 2 2 4 = true := by decide +kernel
theorem end1386 : p1386.tail s1386 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
