import Cover.CruiseCorrect
import Cover.Packets.J042

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core2036 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(25, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(26, -1)],[(19, -1)],[(19, -1)],[(17, -1),(18, -1)],[(23, -1)],[(22, -1)],[(21, -1),(24, -1)],[(20, -1),(24, -1)],[(22, -1),(23, -1)],[(11, -1),(12, -1),(13, -1)],[(14, -1),(15, -1),(16, -1)]]⟩
def vol2036 : Nat := 0x5c17432a5641ace5d6000000000000000
def omit2036 : Nat := 0x0
def hints2036 : List Hint := []

theorem good2036 : p2036.checkHints (sample core2036 vol2036) omit2036 hints2036 = true := by decide +kernel

theorem pass2036 : p2036.ticks (sample core2036 vol2036) omit2036 = true := by apply Cruise.checkedWhole; decide +kernel

def core2040 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(18, -1)],[(18, -1)],[(26, -1)],[(26, -1)],[(25, -1)],[(25, -1)],[(12, -1),(13, -1)],[(22, -1)],[(21, -1)],[(20, -1),(23, -1)],[(19, -1),(23, -1)],[(21, -1),(22, -1)],[(25, -1),(26, -1)],[(16, -1),(17, -1),(24, -1)],[(14, -1),(15, -1),(24, -1)]]⟩
def vol2040 : Nat := 0x5c325357904424bf0e000000000000000
def omit2040 : Nat := 0x0
def hints2040 : List Hint := []

theorem good2040 : p2040.checkHints (sample core2040 vol2040) omit2040 hints2040 = true := by decide +kernel

theorem pass2040 : p2040.ticks (sample core2040 vol2040) omit2040 = true := by apply Cruise.checkedWhole; decide +kernel

def core2043 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(19, -1),(20, -1)],[(19, -1),(20, -1)],[(19, -1),(20, -1)],[(21, -1)],[(21, -1)],[(14, -1),(15, -1),(16, -1)],[(14, -1),(15, -1),(16, -1)],[(17, -1),(18, -1)],[(25, -1)],[(24, -1)],[(23, -1),(26, -1)],[(22, -1),(26, -1)],[(24, -1),(25, -1)]]⟩
def vol2043 : Nat := 0x5c2a7b05595d57999c000000000000000
def omit2043 : Nat := 0x0
def hints2043 : List Hint := []

theorem good2043 : p2043.checkHints (sample core2043 vol2043) omit2043 hints2043 = true := by decide +kernel

theorem pass2043 : p2043.ticks (sample core2043 vol2043) omit2043 = true := by apply Cruise.checkedWhole; decide +kernel

def core2049 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(20, -1)],[(19, -1)],[(19, -1)],[(17, -1),(18, -1)],[(14, -1),(15, -1),(16, -1)],[(22, -1),(23, -1)],[(21, -1),(24, -1)],[(21, -1),(26, -1)],[(22, -1),(25, -1)],[(24, -1),(26, 1)],[(23, -1),(25, 1)]]⟩
def vol2049 : Nat := 0x5c39e439a892a7f2caf00000000000000
def omit2049 : Nat := 0x0
def hints2049 : List Hint := []

theorem good2049 : p2049.checkHints (sample core2049 vol2049) omit2049 hints2049 = true := by decide +kernel

theorem pass2049 : p2049.ticks (sample core2049 vol2049) omit2049 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
