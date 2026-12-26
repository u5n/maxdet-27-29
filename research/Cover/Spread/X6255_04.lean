import Cover.Widen.Extra6255
import Cover.Spread.Root6255

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6255_4 : gate p6255wide (atSample p6255wide core6255 vol6255) omit6255 5 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6255_4_0 : trial p6255wide (atSample p6255wide core6255 vol6255) omit6255 5 0 18 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6255_4 : rest p6255wide (atSample p6255wide core6255 vol6255) omit6255 5 18 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6255_4 : segment p6255wide (atSample p6255wide core6255 vol6255) omit6255 5 1 = true := one_row gate6255_4 (together trial6255_4_0 rest6255_4)

end Upper29.Cover.Ends.Fast
