import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem part6680_22 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 24 3 = true := by apply Cruise.checkedSegment; decide +kernel
theorem gate6680_23 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 27 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_23_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 27 0 8 = true := by apply Cruise.checkedTrial; decide +kernel
theorem trial6680_23_1 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 27 8 11 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_23 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 27 19 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_23 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 27 1 = true := one_row gate6680_23 (together trial6680_23_0 (together trial6680_23_1 rest6680_23))

end Upper29.Cover.Ends.Fast
