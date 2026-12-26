import Cover.CruiseCorrect
import Cover.Packets.J012

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0591 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(9, -1),(10, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(17, -1),(18, -1)],[(19, -1),(20, -1)]]⟩
def vol0591 : Nat := 0x5bdd78ea5fa80653733b0000000000000
def omit0591 : Nat := 0x0
def hints0591 : List Hint := []

theorem good0591 : p0591.checkHints (sample core0591 vol0591) omit0591 hints0591 = true := by decide +kernel

theorem part0591_0 : segment p0591 (atSample p0591 core0591 vol0591) omit0591 0 21 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part0591_1 : segment p0591 (atSample p0591 core0591 vol0591) omit0591 21 49 = true := by apply Cruise.checkedSegment; decide +kernel
theorem last0591 : suffix p0591 (atSample p0591 core0591 vol0591) omit0591 70 = true := by apply Cruise.checkedSuffix; decide +kernel

theorem pass0591 : p0591.ticks (sample core0591 vol0591) omit0591 = true := assembled (segments part0591_0 (segments part0591_1 last0591))

end Upper29.Cover.Ends.Fast
