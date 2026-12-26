import Cover.Lift23
import Cover.Segment23_00
import Cover.Segment23_01

namespace Upper29.Cover
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem walk23 : Segment bank23 bank24 23 0 bank23.size :=
  (Segment.merge part23_0 part23_1)

theorem coverage24 : Covers 24 bank24 := advance coverage23 walk23

end Upper29.Cover
