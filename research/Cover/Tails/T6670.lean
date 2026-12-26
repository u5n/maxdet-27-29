import Cover.Spread.X6670_00
import Cover.Spread.X6670_01
import Cover.Spread.X6670_02
import Cover.Spread.X6670_03
import Cover.Spread.X6670_04

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem last6670 : suffix p6670 (atSample p6670 core6670 vol6670) omit6670 134 = true := by apply Cruise.checkedSuffix; decide +kernel

theorem pass6670 : p6670.ticks (sample core6670 vol6670) omit6670 = true := assembled (segments part6670_0 (segments part6670_1 (segments part6670_2 (segments part6670_3 (segments part6670_4 (segments part6670_5 (segments part6670_6 (segments part6670_7 (segments part6670_8 (segments part6670_9 (segments part6670_10 (segments part6670_11 (segments part6670_12 (segments part6670_13 (segments part6670_14 (segments part6670_15 (segments part6670_16 (segments part6670_17 (segments part6670_18 (segments part6670_19 last6670))))))))))))))))))))

end Upper29.Cover.Ends.Fast
