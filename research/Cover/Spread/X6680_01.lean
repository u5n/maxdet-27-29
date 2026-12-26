import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6680_2 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 2 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_2_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 2 0 19 = true := by apply Cruise.checkedTrial; decide +kernel
theorem trial6680_2_1 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 2 19 19 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_2 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 2 38 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_2 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 2 1 = true := one_row gate6680_2 (together trial6680_2_0 (together trial6680_2_1 rest6680_2))

theorem gate6680_3 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 3 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_3_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 3 0 19 = true := by apply Cruise.checkedTrial; decide +kernel
theorem trial6680_3_1 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 3 19 19 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_3 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 3 38 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_3 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 3 1 = true := one_row gate6680_3 (together trial6680_3_0 (together trial6680_3_1 rest6680_3))

end Upper29.Cover.Ends.Fast
