import Cover.Census
import Cover.Packets.J009
import Cover.Sheets.H0432
import Cover.Sheets.H0433
import Cover.Sheets.H0436
import Cover.Sheets.H0437
import Cover.Sheets.H0440
import Cover.Sheets.H0441
import Cover.Sheets.H0443
import Cover.Sheets.H0444
import Cover.Sheets.H0446
import Cover.Sheets.H0453
import Cover.Sheets.H0455
import Cover.Sheets.H0457
import Cover.Sheets.H0459
import Cover.Sheets.H0463
import Cover.Sheets.H0464
import Cover.Sheets.H0465
import Cover.Sheets.H0467
import Cover.Sheets.H0468
import Cover.Sheets.H0474
import Cover.Sheets.H0478

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 120000000
set_option maxRecDepth 22000

theorem ready0432 : p0432.census s0432 2 2 4 = true := by decide +kernel
theorem end0432 : p0432.tail s0432 = true := by decide +kernel
theorem ready0433 : p0433.census s0433 1 1 1 = true := by decide +kernel
theorem end0433 : p0433.tail s0433 = true := by decide +kernel
theorem ready0436 : p0436.census s0436 1 1 1 = true := by decide +kernel
theorem end0436 : p0436.tail s0436 = true := by decide +kernel
theorem ready0437 : p0437.census s0437 0 0 0 = true := by decide +kernel
theorem end0437 : p0437.tail s0437 = true := by decide +kernel
theorem ready0440 : p0440.census s0440 1 1 1 = true := by decide +kernel
theorem end0440 : p0440.tail s0440 = true := by decide +kernel
theorem ready0441 : p0441.census s0441 2 2 4 = true := by decide +kernel
theorem end0441 : p0441.tail s0441 = true := by decide +kernel
theorem ready0443 : p0443.census s0443 4 4 16 = true := by decide +kernel
theorem end0443 : p0443.tail s0443 = true := by decide +kernel
theorem ready0444 : p0444.census s0444 5 4 20 = true := by decide +kernel
theorem end0444 : p0444.tail s0444 = true := by decide +kernel
theorem ready0446 : p0446.census s0446 15 2 16 = true := by decide +kernel
theorem end0446 : p0446.tail s0446 = true := by decide +kernel
theorem ready0453 : p0453.census s0453 2 2 3 = true := by decide +kernel
theorem end0453 : p0453.tail s0453 = true := by decide +kernel
theorem ready0454 : p0454.census s0454 1 1 1 = true := by decide +kernel
theorem end0454 : p0454.tail s0454 = true := by decide +kernel
theorem ready0456 : p0456.census s0456 2 2 4 = true := by decide +kernel
theorem end0456 : p0456.tail s0456 = true := by decide +kernel
theorem ready0457 : p0457.census s0457 10 10 63 = true := by decide +kernel
theorem end0457 : p0457.tail s0457 = true := by decide +kernel
theorem ready0459 : p0459.census s0459 0 0 0 = true := by decide +kernel
theorem end0459 : p0459.tail s0459 = true := by decide +kernel
theorem ready0460 : p0460.census s0460 0 0 0 = true := by decide +kernel
theorem end0460 : p0460.tail s0460 = true := by decide +kernel
theorem ready0463 : p0463.census s0463 1 1 1 = true := by decide +kernel
theorem end0463 : p0463.tail s0463 = true := by decide +kernel
theorem ready0464 : p0464.census s0464 1 1 1 = true := by decide +kernel
theorem end0464 : p0464.tail s0464 = true := by decide +kernel
theorem ready0465 : p0465.census s0465 1 1 1 = true := by decide +kernel
theorem end0465 : p0465.tail s0465 = true := by decide +kernel
theorem ready0467 : p0467.census s0467 1 1 1 = true := by decide +kernel
theorem end0467 : p0467.tail s0467 = true := by decide +kernel
theorem ready0468 : p0468.census s0468 0 0 0 = true := by decide +kernel
theorem end0468 : p0468.tail s0468 = true := by decide +kernel
theorem ready0469 : p0469.census s0469 2 2 4 = true := by decide +kernel
theorem end0469 : p0469.tail s0469 = true := by decide +kernel
theorem ready0475 : p0475.census s0475 0 0 0 = true := by decide +kernel
theorem end0475 : p0475.tail s0475 = true := by decide +kernel
theorem ready0479 : p0479.census s0479 1 1 1 = true := by decide +kernel
theorem end0479 : p0479.tail s0479 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
