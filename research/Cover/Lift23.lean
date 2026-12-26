import Cover.Lift22
import Cover.Segment22_00

namespace Upper29.Cover
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem walk22 : Segment bank22 bank23 22 0 bank22.size :=
  part22_0

theorem coverage23 : Covers 23 bank23 := advance coverage22 walk22

end Upper29.Cover
