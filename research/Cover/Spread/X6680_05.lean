import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem gate6680_10 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 12 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_10_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 12 0 21 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_10 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 12 21 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_10 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 12 1 = true := one_row gate6680_10 (together trial6680_10_0 rest6680_10)

theorem gate6680_11 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 13 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_11_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 13 0 21 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_11 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 13 21 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_11 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 13 1 = true := one_row gate6680_11 (together trial6680_11_0 rest6680_11)

end Upper29.Cover.Ends.Fast
