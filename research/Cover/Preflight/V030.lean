import Cover.Census
import Cover.Packets.J030
import Cover.Sheets.H1443
import Cover.Sheets.H1445
import Cover.Sheets.H1447
import Cover.Sheets.H1451
import Cover.Sheets.H1453
import Cover.Sheets.H1455
import Cover.Sheets.H1456
import Cover.Sheets.H1458
import Cover.Sheets.H1461

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready1443 : p1443.census s1443 8 4 32 = true := by decide +kernel
theorem end1443 : p1443.tail s1443 = true := by decide +kernel
theorem ready1444 : p1444.census s1444 0 0 0 = true := by decide +kernel
theorem end1444 : p1444.tail s1444 = true := by decide +kernel
theorem ready1445 : p1445.census s1445 0 0 0 = true := by decide +kernel
theorem end1445 : p1445.tail s1445 = true := by decide +kernel
theorem ready1446 : p1446.census s1446 1 1 1 = true := by decide +kernel
theorem end1446 : p1446.tail s1446 = true := by decide +kernel
theorem ready1447 : p1447.census s1447 0 0 0 = true := by decide +kernel
theorem end1447 : p1447.tail s1447 = true := by decide +kernel
theorem ready1449 : p1449.census s1449 1 1 1 = true := by decide +kernel
theorem end1449 : p1449.tail s1449 = true := by decide +kernel
theorem ready1452 : p1452.census s1452 0 0 0 = true := by decide +kernel
theorem end1452 : p1452.tail s1452 = true := by decide +kernel
theorem ready1454 : p1454.census s1454 0 0 0 = true := by decide +kernel
theorem end1454 : p1454.tail s1454 = true := by decide +kernel
theorem ready1455 : p1455.census s1455 0 0 0 = true := by decide +kernel
theorem end1455 : p1455.tail s1455 = true := by decide +kernel
theorem ready1457 : p1457.census s1457 0 0 0 = true := by decide +kernel
theorem end1457 : p1457.tail s1457 = true := by decide +kernel
theorem ready1458 : p1458.census s1458 0 0 0 = true := by decide +kernel
theorem end1458 : p1458.tail s1458 = true := by decide +kernel
theorem ready1459 : p1459.census s1459 0 0 0 = true := by decide +kernel
theorem end1459 : p1459.tail s1459 = true := by decide +kernel
theorem ready1460 : p1460.census s1460 2 2 4 = true := by decide +kernel
theorem end1460 : p1460.tail s1460 = true := by decide +kernel
theorem ready1462 : p1462.census s1462 0 0 0 = true := by decide +kernel
theorem end1462 : p1462.tail s1462 = true := by decide +kernel
theorem ready1463 : p1463.census s1463 0 0 0 = true := by decide +kernel
theorem end1463 : p1463.tail s1463 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
