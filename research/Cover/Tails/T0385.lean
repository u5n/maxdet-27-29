import Cover.Subtask
import Cover.Packets.J008

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0385 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(17, -1),(18, -1)],[(17, -1),(18, -1)],[(15, -1),(16, -1)],[(15, -1),(16, -1)],[(21, -1),(22, -1)],[(21, -1),(22, -1)],[(19, -1),(20, -1)],[(19, -1),(20, -1)],[(24, -1)],[(23, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)]]⟩
def vol0385 : Nat := 0x5aa19fc769a5360a25a00000000000000
def omit0385 : Nat := 0x0
def hints0385 : List Hint := []

theorem good0385 : p0385.checkHints (sample core0385 vol0385) omit0385 hints0385 = true := by decide +kernel

theorem pass0385 : p0385.ticks (sample core0385 vol0385) omit0385 = true := by decide +kernel

def core0413 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(18, -1),(19, -1)],[(18, -1),(19, -1)],[(16, -1),(17, -1)],[(16, -1),(17, -1)],[(10, -1),(11, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(26, -1)],[(25, -1)],[(24, -1),(26, -1)],[(23, -1),(25, -1)]]⟩
def vol0413 : Nat := 0x5a9f54f1aeba29cba3db0000000000000
def omit0413 : Nat := 0x0
def hints0413 : List Hint := []

theorem good0413 : p0413.checkHints (sample core0413 vol0413) omit0413 hints0413 = true := by decide +kernel

theorem pass0413 : p0413.ticks (sample core0413 vol0413) omit0413 = true := by decide +kernel

end Upper29.Cover.Ends.Fast
