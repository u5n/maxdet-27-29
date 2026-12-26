import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem part6680_28 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 32 2 = true := by apply Cruise.checkedSegment; decide +kernel
theorem gate6680_29 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 34 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_29_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 34 0 7 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_29 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 34 7 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_29 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 34 1 = true := one_row gate6680_29 (together trial6680_29_0 rest6680_29)

end Upper29.Cover.Ends.Fast
