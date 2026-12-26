import Cover.CruiseCorrect
import Cover.Packets.J098

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core4719 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(20, -1)],[(19, -1)],[(19, -1)],[(17, -1),(18, -1),(20, -1)],[(14, -1),(15, -1),(16, -1),(19, -1)],[(22, -1)],[(21, -1),(23, 1)],[(22, 1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol4719 : Nat := 0x5cd206936123d32823b70000000000000
def omit4719 : Nat := 0x0
def hints4719 : List Hint := []

theorem good4719 : p4719.checkHints (sample core4719 vol4719) omit4719 hints4719 = true := by decide +kernel

theorem pass4719 : p4719.ticks (sample core4719 vol4719) omit4719 = true := by apply Cruise.checkedWhole; decide +kernel

def core4728 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(19, -1)],[(19, -1)],[(17, -1),(18, -1)],[(21, -1)],[(20, -1),(22, 1)],[(21, 1)],[(24, -1),(26, 1)],[(23, -1),(25, 1)],[(24, 1),(26, -1)],[(23, 1),(25, -1)]]⟩
def vol4728 : Nat := 0x5daa4df1bdaee6cd08170000000000000
def omit4728 : Nat := 0x0
def hints4728 : List Hint := []

theorem good4728 : p4728.checkHints (sample core4728 vol4728) omit4728 hints4728 = true := by decide +kernel

theorem pass4728 : p4728.ticks (sample core4728 vol4728) omit4728 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
