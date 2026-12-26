import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6680_12 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 14 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_12_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 14 0 24 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_12 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 14 24 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_12 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 14 1 = true := one_row gate6680_12 (together trial6680_12_0 rest6680_12)

theorem gate6680_13 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 15 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_13_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 15 0 17 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_13 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 15 17 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_13 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 15 1 = true := one_row gate6680_13 (together trial6680_13_0 rest6680_13)

end Upper29.Cover.Ends.Fast
