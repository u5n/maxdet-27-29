import Cover.Subtask
import Cover.Packets.J067

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core3224 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(19, -1)],[(19, -1)],[(19, -1)],[(21, -1)],[(21, -1)],[(14, -1),(15, -1),(16, -1)],[(21, -1),(22, -1)],[(17, -1),(18, -1),(20, -1)],[(20, -1),(23, 1)],[(22, 1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol3224 : Nat := 0x5ca2ae830a5a2fd5c12c0000000000000
def omit3224 : Nat := 0x0
def hints3224 : List Hint := []

theorem good3224 : p3224.checkHints (sample core3224 vol3224) omit3224 hints3224 = true := by decide +kernel

theorem pass3224 : p3224.ticks (sample core3224 vol3224) omit3224 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
