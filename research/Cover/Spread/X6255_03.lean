import Cover.Widen.Extra6255
import Cover.Spread.Root6255

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6255_3 : gate p6255wide (atSample p6255wide core6255 vol6255) omit6255 4 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6255_3_0 : trial p6255wide (atSample p6255wide core6255 vol6255) omit6255 4 0 89 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6255_3 : rest p6255wide (atSample p6255wide core6255 vol6255) omit6255 4 89 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6255_3 : segment p6255wide (atSample p6255wide core6255 vol6255) omit6255 4 1 = true := one_row gate6255_3 (together trial6255_3_0 rest6255_3)

end Upper29.Cover.Ends.Fast
