import Cover.CruiseCorrect
import Cover.Packets.J017

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0836 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(21, -1)],[(21, -1)],[(18, -1),(19, -1)],[(18, -1),(19, -1)],[(16, -1),(17, -1)],[(16, -1),(17, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(25, -1)],[(24, -1)],[(23, -1),(26, -1)],[(22, -1),(26, -1)],[(24, -1),(25, -1)]]⟩
def vol0836 : Nat := 0x5c0276cfe0b28899ae000000000000000
def omit0836 : Nat := 0x0
def hints0836 : List Hint := []

theorem good0836 : p0836.checkHints (sample core0836 vol0836) omit0836 hints0836 = true := by decide +kernel

theorem pass0836 : p0836.ticks (sample core0836 vol0836) omit0836 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
