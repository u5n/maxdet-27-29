import Cover.CruiseCorrect
import Cover.Packets.J007

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0351 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(19, -1),(20, -1)],[(19, -1),(20, -1)],[(17, -1),(18, -1)],[(17, -1),(18, -1)],[(22, -1)],[(21, -1)],[(9, -1),(10, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)]]⟩
def vol0351 : Nat := 0x5a9059135c8e38cf1ae00000000000000
def omit0351 : Nat := 0x0
def hints0351 : List Hint := []

theorem good0351 : p0351.checkHints (sample core0351 vol0351) omit0351 hints0351 = true := by decide +kernel

theorem pass0351 : p0351.ticks (sample core0351 vol0351) omit0351 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
