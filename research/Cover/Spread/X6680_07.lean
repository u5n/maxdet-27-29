import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6680_14 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 16 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_14_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 16 0 17 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_14 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 16 17 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_14 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 16 1 = true := one_row gate6680_14 (together trial6680_14_0 rest6680_14)

theorem gate6680_15 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 17 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_15_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 17 0 14 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_15 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 17 14 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_15 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 17 1 = true := one_row gate6680_15 (together trial6680_15_0 rest6680_15)

end Upper29.Cover.Ends.Fast
