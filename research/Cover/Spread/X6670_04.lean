import Cover.Spread.Root6670

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem gate6670_16 : gate p6670 (atSample p6670 core6670 vol6670) omit6670 78 = true := by apply Cruise.checkedGate; decide +kernel
theorem trial6670_16_0 : trial p6670 (atSample p6670 core6670 vol6670) omit6670 78 0 9 = true := by apply Cruise.checkedTrial; decide +kernel
theorem rest6670_16 : rest p6670 (atSample p6670 core6670 vol6670) omit6670 78 9 = true := by apply Cruise.checkedRest; decide +kernel
theorem part6670_16 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 78 1 = true := one_row gate6670_16 (together trial6670_16_0 rest6670_16)

theorem part6670_17 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 79 8 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part6670_18 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 87 12 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part6670_19 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 99 35 = true := by apply Cruise.checkedSegment; decide +kernel

end Upper29.Cover.Ends.Fast
