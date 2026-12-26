import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem gate6680_32 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 41 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_32_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 41 0 18 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_32 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 41 18 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_32 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 41 1 = true := one_row gate6680_32 (together trial6680_32_0 rest6680_32)

theorem gate6680_33 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 42 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_33_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 42 0 18 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_33 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 42 18 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_33 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 42 1 = true := one_row gate6680_33 (together trial6680_33_0 rest6680_33)

end Upper29.Cover.Ends.Fast
