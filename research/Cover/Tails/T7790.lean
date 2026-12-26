import Cover.CruiseCorrect
import Cover.Packets.J162

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core7790 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(23, -1)],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(24, -1)],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(17, -1),(18, -1)],[(19, -1),(20, -1)],[(11, -1),(12, -1),(13, -1)],[(14, -1),(15, -1),(16, -1)],[(26, 1)],[(25, 1)]]⟩
def vol7790 : Nat := 0x5c7006a8d49418693c900000000000000
def omit7790 : Nat := 0x0
def hints7790 : List Hint := []

theorem good7790 : p7790.checkHints (sample core7790 vol7790) omit7790 hints7790 = true := by decide +kernel

theorem pass7790 : p7790.ticks (sample core7790 vol7790) omit7790 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
