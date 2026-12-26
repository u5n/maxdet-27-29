import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6680_18 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 20 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_18_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 20 0 25 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_18 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 20 25 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_18 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 20 1 = true := one_row gate6680_18 (together trial6680_18_0 rest6680_18)

theorem part6680_19 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 21 1 = true := by apply Cruise.checkedSegment; decide +kernel

end Upper29.Cover.Ends.Fast
