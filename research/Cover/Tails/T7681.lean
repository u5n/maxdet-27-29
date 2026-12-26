import Cover.CruiseCorrect
import Cover.Packets.J160

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core7681 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(20, -1)],[(17, -1),(18, -1),(19, -1)],[(22, -1),(24, 1)],[(21, -1),(23, 1)],[(22, 1),(24, -1)],[(21, 1),(23, -1)],[(26, 1)],[(25, 1)]]⟩
def vol7681 : Nat := 0x5de356395b70fce562780000000000000
def omit7681 : Nat := 0x0
def hints7681 : List Hint := []

theorem good7681 : p7681.checkHints (sample core7681 vol7681) omit7681 hints7681 = true := by decide +kernel

theorem pass7681 : p7681.ticks (sample core7681 vol7681) omit7681 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
