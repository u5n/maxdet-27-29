import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6680_16 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 18 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_16_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 18 0 14 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_16 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 18 14 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_16 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 18 1 = true := one_row gate6680_16 (together trial6680_16_0 rest6680_16)

theorem gate6680_17 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 19 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_17_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 19 0 25 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_17 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 19 25 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_17 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 19 1 = true := one_row gate6680_17 (together trial6680_17_0 rest6680_17)

end Upper29.Cover.Ends.Fast
