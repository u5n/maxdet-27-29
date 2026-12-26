import Cover.Widen.Extra6255
import Cover.Spread.Root6255

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem trial6255_0_4 : trial p6255wide (atSample p6255wide core6255 vol6255) omit6255 0 231 43 = true := by apply Cruise.checkedTrial; decide +kernel
theorem trial6255_0_5 : trial p6255wide (atSample p6255wide core6255 vol6255) omit6255 0 274 67 = true := by apply Cruise.checkedTrial; decide +kernel

end Upper29.Cover.Ends.Fast
