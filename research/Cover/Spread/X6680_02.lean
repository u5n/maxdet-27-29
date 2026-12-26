import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem part6680_4 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 4 1 = true := by apply Cruise.checkedSegment; decide +kernel
theorem gate6680_5 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 5 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_5_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 5 0 14 = true := by apply Cruise.checkedTrial; decide +kernel
theorem trial6680_5_1 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 5 14 10 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_5 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 5 24 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_5 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 5 1 = true := one_row gate6680_5 (together trial6680_5_0 (together trial6680_5_1 rest6680_5))

end Upper29.Cover.Ends.Fast
