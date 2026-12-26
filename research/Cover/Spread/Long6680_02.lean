import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem trial6680_0_2 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 0 58 28 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_0 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 0 86 = true := by apply Cruise.checkedRest; decide +kernel

end Upper29.Cover.Ends.Fast
