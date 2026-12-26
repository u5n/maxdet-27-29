import Cover.CruiseCorrect
import Cover.Packets.J109

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core5236 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(25, -1)],[(25, -1)],[(21, -1)],[(20, -1)],[(14, -1),(15, -1)],[(16, -1),(17, -1),(24, 1)],[(23, 1)],[(18, -1),(19, -1),(26, 1)],[(25, 1)]]⟩
def vol5236 : Nat := 0x5d906382084bf73341800000000000000
def omit5236 : Nat := 0x0
def hints5236 : List Hint := []

theorem good5236 : p5236.checkHints (sample core5236 vol5236) omit5236 hints5236 = true := by decide +kernel

theorem pass5236 : p5236.ticks (sample core5236 vol5236) omit5236 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
