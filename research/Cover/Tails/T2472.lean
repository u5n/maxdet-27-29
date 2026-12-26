import Cover.CruiseCorrect
import Cover.Packets.J051

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core2472 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[(24, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(26, -1)],[(23, -1)],[(23, -1)],[(22, -1)],[(21, -1)],[(19, -1),(20, -1)],[(10, -1),(11, -1),(12, -1)],[(13, -1),(14, -1),(15, -1)],[(16, -1),(17, -1),(18, -1)]]⟩
def vol2472 : Nat := 0x5c11876a153990dc06800000000000000
def omit2472 : Nat := 0x0
def hints2472 : List Hint := []

theorem good2472 : p2472.checkHints (sample core2472 vol2472) omit2472 hints2472 = true := by decide +kernel

theorem pass2472 : p2472.ticks (sample core2472 vol2472) omit2472 = true := by apply Cruise.checkedWhole; decide +kernel

def core2481 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(23, -1)],[(23, -1)],[(23, -1)],[(22, -1)],[(22, -1)],[(26, -1)],[(26, -1)],[(25, -1)],[(25, -1)],[(21, -1)],[(20, -1)],[(14, -1),(15, -1)],[(11, -1),(12, -1),(13, -1)],[(25, -1),(26, -1)],[(18, -1),(19, -1),(24, -1)],[(16, -1),(17, -1),(24, -1)]]⟩
def vol2481 : Nat := 0x5c2c9848e1e588f694600000000000000
def omit2481 : Nat := 0x0
def hints2481 : List Hint := []

theorem good2481 : p2481.checkHints (sample core2481 vol2481) omit2481 hints2481 = true := by decide +kernel

theorem pass2481 : p2481.ticks (sample core2481 vol2481) omit2481 = true := by apply Cruise.checkedWhole; decide +kernel

def core2491 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(23, -1)],[(23, -1)],[(26, -1)],[(26, -1)],[(25, -1)],[(25, -1)],[(12, -1),(13, -1)],[(22, -1)],[(21, -1),(23, -1)],[(14, -1),(15, -1),(22, -1)],[(25, -1),(26, -1)],[(18, -1),(19, -1),(24, -1)],[(16, -1),(17, -1),(24, -1)]]⟩
def vol2491 : Nat := 0x5c3f3086a5909c6d4efb0000000000000
def omit2491 : Nat := 0x0
def hints2491 : List Hint := []

theorem good2491 : p2491.checkHints (sample core2491 vol2491) omit2491 hints2491 = true := by decide +kernel

theorem pass2491 : p2491.ticks (sample core2491 vol2491) omit2491 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
