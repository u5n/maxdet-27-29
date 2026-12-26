import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem part6680_20 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 22 1 = true := by apply Cruise.checkedSegment; decide +kernel
theorem gate6680_21 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 23 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_21_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 23 0 9 = true := by apply Cruise.checkedTrial; decide +kernel
theorem trial6680_21_1 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 23 9 19 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_21 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 23 28 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_21 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 23 1 = true := one_row gate6680_21 (together trial6680_21_0 (together trial6680_21_1 rest6680_21))

end Upper29.Cover.Ends.Fast
