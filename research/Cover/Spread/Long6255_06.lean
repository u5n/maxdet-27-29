import Cover.Widen.Extra6255
import Cover.Spread.Root6255

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem rest6255_0 : rest p6255wide (atSample p6255wide core6255 vol6255) omit6255 0 435 = true := by apply Cruise.checkedRest; decide +kernel

end Upper29.Cover.Ends.Fast
