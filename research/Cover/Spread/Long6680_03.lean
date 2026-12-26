import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem trial6680_1_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 1 0 25 = true := by apply Cruise.checkedTrial; decide +kernel
theorem trial6680_1_1 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 1 25 33 = true := by apply Cruise.checkedTrial; decide +kernel

end Upper29.Cover.Ends.Fast
