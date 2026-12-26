import Cover.Lift24
import Cover.Segment24_00
import Cover.Segment24_01
import Cover.Segment24_02

namespace Upper29.Cover
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem walk24 : Segment bank24 bank25 24 0 bank24.size :=
  (Segment.merge part24_0 (Segment.merge part24_1 part24_2))

theorem coverage25 : Covers 25 bank25 := advance coverage24 walk24

end Upper29.Cover
