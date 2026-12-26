import Cover.Lift25
import Cover.Segment25_00
import Cover.Segment25_01
import Cover.Segment25_02
import Cover.Segment25_03
import Cover.Segment25_04
import Cover.Segment25_05
import Cover.Segment25_06
import Cover.Segment25_07
import Cover.Segment25_08
import Cover.Segment25_09
import Cover.Segment25_10

namespace Upper29.Cover
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem walk25 : Segment bank25 bank26 25 0 bank25.size :=
  (Segment.merge (Segment.merge (Segment.merge part25_0 part25_1) (Segment.merge part25_2 (Segment.merge part25_3 part25_4))) (Segment.merge (Segment.merge part25_5 (Segment.merge part25_6 part25_7)) (Segment.merge part25_8 (Segment.merge part25_9 part25_10))))

theorem coverage26 : Covers 26 bank26 := advance coverage25 walk25

end Upper29.Cover
