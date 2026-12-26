import Cover.Subtask
import Cover.Packets.J020

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core1003 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[(18, -1)],[(18, -1)],[(19, -1)],[(19, -1)],[(20, -1)],[(20, -1)],[(25, -1)],[(25, -1)],[(10, -1),(11, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(23, -1)],[(26, -1)],[(21, -1),(26, -1)],[(25, -1),(26, -1)],[(16, -1),(17, -1),(24, -1)],[(22, -1),(23, -1),(24, -1)]]⟩
def vol1003 : Nat := 0x5ad210d489575a76ef280000000000000
def omit1003 : Nat := 0x0
def hints1003 : List Hint := []

theorem good1003 : p1003.checkHints (sample core1003 vol1003) omit1003 hints1003 = true := by decide +kernel

theorem pass1003 : p1003.ticks (sample core1003 vol1003) omit1003 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
