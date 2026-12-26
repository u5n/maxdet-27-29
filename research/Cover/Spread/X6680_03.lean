import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6680_6 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 6 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_6_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 6 0 14 = true := by apply Cruise.checkedTrial; decide +kernel
theorem trial6680_6_1 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 6 14 10 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_6 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 6 24 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_6 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 6 1 = true := one_row gate6680_6 (together trial6680_6_0 (together trial6680_6_1 rest6680_6))

theorem gate6680_7 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 7 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_7_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 7 0 21 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_7 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 7 21 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_7 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 7 1 = true := one_row gate6680_7 (together trial6680_7_0 rest6680_7)

end Upper29.Cover.Ends.Fast
