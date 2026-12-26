import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem gate6680_40 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 63 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_40_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 63 0 12 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_40 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 63 12 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_40 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 63 1 = true := one_row gate6680_40 (together trial6680_40_0 rest6680_40)

theorem gate6680_41 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 64 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_41_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 64 0 12 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_41 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 64 12 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_41 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 64 1 = true := one_row gate6680_41 (together trial6680_41_0 rest6680_41)

end Upper29.Cover.Ends.Fast
