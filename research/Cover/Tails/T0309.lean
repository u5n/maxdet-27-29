import Cover.CruiseCorrect
import Cover.Packets.J006

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0309 : Raw := ⟨[[],[],[],[],[],[],[],[],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(20, -1),(21, -1)],[(20, -1),(21, -1)],[(18, -1),(19, -1)],[(18, -1),(19, -1)],[(8, -1),(9, -1)],[(10, -1),(11, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(16, -1),(17, -1)]]⟩
def vol0309 : Nat := 0x59415a678ec3c31ce1ef0000000000000
def omit0309 : Nat := 0x0
def hints0309 : List Hint := []

theorem good0309 : p0309.checkHints (sample core0309 vol0309) omit0309 hints0309 = true := by decide +kernel

theorem part0309_0 : segment p0309 (atSample p0309 core0309 vol0309) omit0309 0 7 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part0309_1 : segment p0309 (atSample p0309 core0309 vol0309) omit0309 7 2 = true := by apply Cruise.checkedSegment; decide +kernel
theorem last0309 : suffix p0309 (atSample p0309 core0309 vol0309) omit0309 9 = true := by apply Cruise.checkedSuffix; decide +kernel

theorem pass0309 : p0309.ticks (sample core0309 vol0309) omit0309 = true := assembled (segments part0309_0 (segments part0309_1 last0309))

end Upper29.Cover.Ends.Fast
