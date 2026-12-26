import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6680_24 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 28 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_24_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 28 0 11 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_24 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 28 11 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_24 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 28 1 = true := one_row gate6680_24 (together trial6680_24_0 rest6680_24)

theorem gate6680_25 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 29 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_25_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 29 0 11 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_25 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 29 11 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_25 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 29 1 = true := one_row gate6680_25 (together trial6680_25_0 rest6680_25)

end Upper29.Cover.Ends.Fast
