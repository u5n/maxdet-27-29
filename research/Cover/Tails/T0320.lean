import Cover.Subtask
import Cover.Packets.J006

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0320 : Raw := ⟨[[],[],[],[],[],[],[],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(20, -1)],[(19, -1)],[(7, -1),(8, -1)],[(9, -1),(10, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(17, -1),(18, -1)]]⟩
def vol0320 : Nat := 0x5a7eeec7b2b7465db8200000000000000
def omit0320 : Nat := 0x0
def hints0320 : List Hint := []

theorem good0320 : p0320.checkHints (sample core0320 vol0320) omit0320 hints0320 = true := by decide +kernel

theorem pass0320 : p0320.ticks (sample core0320 vol0320) omit0320 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
