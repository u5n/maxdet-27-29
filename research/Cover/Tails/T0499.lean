import Cover.Subtask
import Cover.Packets.J010

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0499 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(26, -1)],[(26, -1)],[(18, -1),(19, -1)],[(18, -1),(19, -1)],[(16, -1),(17, -1)],[(16, -1),(17, -1)],[(21, -1)],[(20, -1)],[(10, -1),(11, -1)],[(12, -1),(13, -1)],[(25, -1)],[(24, -1),(26, -1)],[(14, -1),(15, -1),(25, -1)]]⟩
def vol0499 : Nat := 0x5aaf70e59b67db2558400000000000000
def omit0499 : Nat := 0x0
def hints0499 : List Hint := []

theorem good0499 : p0499.checkHints (sample core0499 vol0499) omit0499 hints0499 = true := by decide +kernel

theorem pass0499 : p0499.ticks (sample core0499 vol0499) omit0499 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
