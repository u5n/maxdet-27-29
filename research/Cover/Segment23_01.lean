import Cover.Walk
import Cover.Steps.D23_0038

namespace Upper29.Cover
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem part23_1 : Segment bank23 bank24 23 253 9 :=
  (Segment.merge (Segment.merge (Segment.merge (Segment.one (step ok_23_253)) (Segment.one (step ok_23_254))) (Segment.merge (Segment.one (step ok_23_255)) (Segment.one (step ok_23_256)))) (Segment.merge (Segment.merge (Segment.one (step ok_23_257)) (Segment.one (step ok_23_258))) (Segment.merge (Segment.one (step ok_23_259)) (Segment.merge (Segment.one (step ok_23_260)) (Segment.one (step ok_23_261))))))

end Upper29.Cover
