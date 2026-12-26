import Cover.Subtask
import Cover.Packets.J000

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0045 : Raw := ⟨[[],[],[],[],[(5, -1)],[(4, -1)],[(7, -1)],[(6, -1)],[(9, -1)],[(8, -1)],[(11, -1)],[(10, -1)],[(13, -1)],[(12, -1)],[(15, -1)],[(14, -1)],[(17, -1)],[(16, -1)],[(19, -1)],[(18, -1)],[(23, -1)],[(24, -1)],[(25, -1)],[(20, -1),(26, -1)],[(21, -1),(26, -1)],[(22, -1),(26, -1)],[(23, -1),(24, -1),(25, -1)]]⟩
def vol0045 : Nat := 0x5939d3f80700000000000000000000000
def omit0045 : Nat := 0x0
def hints0045 : List Hint := []

theorem good0045 : p0045.checkHints (sample core0045 vol0045) omit0045 hints0045 = true := by decide +kernel

theorem pass0045 : p0045.ticks (sample core0045 vol0045) omit0045 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
