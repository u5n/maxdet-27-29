import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem gate6680_0 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 0 = true := by apply Cruise.checkedGate; decide +kernel
theorem gate6680_1 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 1 = true := by apply Cruise.checkedGate; decide +kernel

end Upper29.Cover.Ends.Fast
