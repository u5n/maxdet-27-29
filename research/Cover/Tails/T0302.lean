import Cover.CruiseCorrect
import Cover.Packets.J006

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0302 : Raw := ⟨[[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(6, -1),(7, -1)],[(8, -1),(9, -1)],[(10, -1),(11, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(16, -1),(17, -1)],[(18, -1),(19, -1)]]⟩
def vol0302 : Nat := 0x593091ba1a32a7e591070000000000000
def omit0302 : Nat := 0x0
def hints0302 : List Hint := []

theorem good0302 : p0302.checkHints (sample core0302 vol0302) omit0302 hints0302 = true := by decide +kernel

theorem pass0302 : p0302.ticks (sample core0302 vol0302) omit0302 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
