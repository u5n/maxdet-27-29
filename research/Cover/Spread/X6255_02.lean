import Cover.Widen.Extra6255
import Cover.Spread.Root6255

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem gate6255_2 : gate p6255wide (atSample p6255wide core6255 vol6255) omit6255 3 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6255_2_0 : trial p6255wide (atSample p6255wide core6255 vol6255) omit6255 3 0 68 = true := by apply Cruise.checkedTrial; decide +kernel
theorem trial6255_2_1 : trial p6255wide (atSample p6255wide core6255 vol6255) omit6255 3 68 28 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6255_2 : rest p6255wide (atSample p6255wide core6255 vol6255) omit6255 3 96 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6255_2 : segment p6255wide (atSample p6255wide core6255 vol6255) omit6255 3 1 = true := one_row gate6255_2 (together trial6255_2_0 (together trial6255_2_1 rest6255_2))

end Upper29.Cover.Ends.Fast
