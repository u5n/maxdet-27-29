import Cover.Subtask
import Cover.Packets.J013

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0628 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[(17, -1)],[(17, -1)],[(18, -1)],[(18, -1)],[(19, -1)],[(19, -1)],[(20, -1)],[(20, -1)],[(9, -1),(10, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(22, -1)],[(21, -1),(23, 1)],[(22, 1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol0628 : Nat := 0x59c1cf5c234457528b7b0000000000000
def omit0628 : Nat := 0x0
def hints0628 : List Hint := []

theorem good0628 : p0628.checkHints (sample core0628 vol0628) omit0628 hints0628 = true := by decide +kernel

theorem pass0628 : p0628.ticks (sample core0628 vol0628) omit0628 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
