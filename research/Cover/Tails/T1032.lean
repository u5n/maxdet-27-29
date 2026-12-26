import Cover.Subtask
import Cover.Packets.J021

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core1032 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(21, -1)],[(21, -1)],[(24, -1)],[(24, -1)],[(23, -1),(26, -1)],[(23, -1),(26, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(25, -1)],[(18, -1),(19, -1)],[(16, -1),(17, -1),(25, -1)],[(22, -1),(24, -1),(26, -1)],[(18, -1),(19, -1),(25, -1)]]⟩
def vol1032 : Nat := 0x5b001decb02efa769a600000000000000
def omit1032 : Nat := 0x0
def hints1032 : List Hint := []

theorem good1032 : p1032.checkHints (sample core1032 vol1032) omit1032 hints1032 = true := by decide +kernel

theorem pass1032 : p1032.ticks (sample core1032 vol1032) omit1032 = true := by decide +kernel

def core1038 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[(18, -1)],[(18, -1)],[(19, -1)],[(19, -1)],[(20, -1)],[(20, -1)],[(23, -1)],[(23, -1)],[(10, -1),(11, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(22, -1)],[(21, -1),(23, -1)],[(16, -1),(17, -1),(22, -1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol1038 : Nat := 0x5aefdbc2da3ee2e3fc630000000000000
def omit1038 : Nat := 0x0
def hints1038 : List Hint := []

theorem good1038 : p1038.checkHints (sample core1038 vol1038) omit1038 hints1038 = true := by decide +kernel

theorem pass1038 : p1038.ticks (sample core1038 vol1038) omit1038 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
