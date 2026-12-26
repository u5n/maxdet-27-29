import Cover.Widen.Extra6255
import Cover.Spread.X6255_00
import Cover.Spread.X6255_01
import Cover.Spread.X6255_02
import Cover.Spread.X6255_03
import Cover.Spread.X6255_04
import Cover.Spread.X6255_05
import Cover.Spread.X6255_06
import Cover.Spread.X6255_07
import Cover.Spread.X6255_08
import Cover.Spread.X6255_09
import Cover.Spread.X6255_10

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

theorem last6255 : suffix p6255wide (atSample p6255wide core6255 vol6255) omit6255 149 = true := by apply Cruise.checkedSuffix; decide +kernel

theorem pass6255 : p6255wide.ticks (sample core6255 vol6255) omit6255 = true := assembled (segments part6255_0 (segments part6255_1 (segments part6255_2 (segments part6255_3 (segments part6255_4 (segments part6255_5 (segments part6255_6 (segments part6255_7 (segments part6255_8 (segments part6255_9 (segments part6255_10 last6255)))))))))))

end Upper29.Cover.Ends.Fast
