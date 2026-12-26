import Cover.Spread.Root6670

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem part6670_0 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 0 3 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part6670_1 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 3 1 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part6670_2 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 4 1 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part6670_3 : segment p6670 (atSample p6670 core6670 vol6670) omit6670 5 2 = true := by apply Cruise.checkedSegment; decide +kernel

end Upper29.Cover.Ends.Fast
