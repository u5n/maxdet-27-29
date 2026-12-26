import Cover.Spread.Root6670

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem part6670_4 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 7 9 = true := by apply Cruise.checkedSegment; decide +kernel
theorem gate6670_5 : gate p6670 (atSample p6670 core6670 vol6670) omit6670 16 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6670_5_0 : trial p6670 (atSample p6670 core6670 vol6670) omit6670 16 0 29 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6670_5 : rest p6670 (atSample p6670 core6670 vol6670) omit6670 16 29 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6670_5 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 16 1 = true := one_row gate6670_5 (together trial6670_5_0 rest6670_5)

theorem gate6670_6 : gate p6670 (atSample p6670 core6670 vol6670) omit6670 17 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6670_6_0 : trial p6670 (atSample p6670 core6670 vol6670) omit6670 17 0 29 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6670_6 : rest p6670 (atSample p6670 core6670 vol6670) omit6670 17 29 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6670_6 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 17 1 = true := one_row gate6670_6 (together trial6670_6_0 rest6670_6)

theorem part6670_7 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 18 8 = true := by apply Cruise.checkedSegment; decide +kernel

end Upper29.Cover.Ends.Fast
