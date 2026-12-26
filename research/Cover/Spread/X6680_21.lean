import Cover.Widen.Extra6680
import Cover.Spread.Root6680

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000


theorem gate6680_42 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 65 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_42_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 65 0 16 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_42 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 65 16 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_42 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 65 1 = true := one_row gate6680_42 (together trial6680_42_0 rest6680_42)

theorem gate6680_43 : gate p6680wide (atSample p6680wide core6680 vol6680) omit6680 66 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6680_43_0 : trial p6680wide (atSample p6680wide core6680 vol6680) omit6680 66 0 16 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6680_43 : rest p6680wide (atSample p6680wide core6680 vol6680) omit6680 66 16 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6680_43 : segment p6680wide (atSample p6680wide core6680 vol6680) omit6680 66 1 = true := one_row gate6680_43 (together trial6680_43_0 rest6680_43)

end Upper29.Cover.Ends.Fast
