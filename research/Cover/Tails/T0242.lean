import Cover.CruiseCorrect
import Cover.Packets.J005

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0242 : Raw := ⟨[[],[],[],[],[],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(18, -1)],[(17, -1)],[(20, -1)],[(19, -1)],[(5, -1),(6, -1)],[(7, -1),(8, -1)],[(9, -1),(10, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)]]⟩
def vol0242 : Nat := 0x5924e7f0a7ee0777d9000000000000000
def omit0242 : Nat := 0x0
def hints0242 : List Hint := []

theorem good0242 : p0242.checkHints (sample core0242 vol0242) omit0242 hints0242 = true := by decide +kernel

theorem pass0242 : p0242.ticks (sample core0242 vol0242) omit0242 = true := by apply Cruise.checkedWhole; decide +kernel

def core0253 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(15, -1),(16, -1)],[(15, -1),(16, -1)],[(13, -1),(14, -1)],[(13, -1),(14, -1)],[(19, -1),(20, -1)],[(19, -1),(20, -1)],[(17, -1),(18, -1)],[(17, -1),(18, -1)],[(22, -1)],[(21, -1)],[(24, -1)],[(23, -1)],[(9, -1),(10, -1)],[(11, -1),(12, -1)]]⟩
def vol0253 : Nat := 0x59466e459efb556179000000000000000
def omit0253 : Nat := 0x0
def hints0253 : List Hint := []

theorem good0253 : p0253.checkHints (sample core0253 vol0253) omit0253 hints0253 = true := by decide +kernel

theorem pass0253 : p0253.ticks (sample core0253 vol0253) omit0253 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
