import Cover.Subtask
import Cover.Packets.J048

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core2309 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[(23, -1)],[(23, -1)],[(22, -1)],[(22, -1)],[(19, -1),(20, -1)],[(19, -1),(20, -1)],[(17, -1),(18, -1)],[(17, -1),(18, -1)],[(22, -1),(23, -1)],[(15, -1),(16, -1),(21, -1)],[(13, -1),(14, -1),(21, -1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol2309 : Nat := 0x5b244e581248c72d124b0000000000000
def omit2309 : Nat := 0x0
def hints2309 : List Hint := []

theorem good2309 : p2309.checkHints (sample core2309 vol2309) omit2309 hints2309 = true := by decide +kernel

theorem pass2309 : p2309.ticks (sample core2309 vol2309) omit2309 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
