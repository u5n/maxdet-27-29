import Cover.CruiseCorrect
import Cover.Packets.J088

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core4240 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(20, -1)],[(17, -1),(18, -1),(19, -1)],[(22, -1),(23, -1)],[(21, -1),(24, -1)],[(21, -1),(26, -1)],[(22, -1),(25, -1)],[(24, -1),(26, 1)],[(23, -1),(25, 1)]]⟩
def vol4240 : Nat := 0x5ef5fde4c350e70011800000000000000
def omit4240 : Nat := 0x0
def hints4240 : List Hint := []

theorem good4240 : p4240.checkHints (sample core4240 vol4240) omit4240 hints4240 = true := by decide +kernel

theorem part4240_0 : segment p4240 (atSample p4240 core4240 vol4240) omit4240 0 5 = true := by apply Cruise.checkedSegment; decide +kernel
theorem last4240 : suffix p4240 (atSample p4240 core4240 vol4240) omit4240 5 = true := by apply Cruise.checkedSuffix; decide +kernel

theorem pass4240 : p4240.ticks (sample core4240 vol4240) omit4240 = true := assembled (segments part4240_0 last4240)

end Upper29.Cover.Ends.Fast
