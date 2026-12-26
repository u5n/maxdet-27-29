import Cover.CruiseCorrect
import Cover.Packets.J038

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core1849 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(20, -1)],[(20, -1)],[(24, -1)],[(24, -1)],[(23, -1)],[(23, -1)],[(25, -1)],[(25, -1)],[(12, -1),(13, -1)],[(24, -1),(26, -1)],[(23, -1),(26, -1)],[(16, -1),(17, -1),(22, -1)],[(14, -1),(15, -1),(21, -1)],[(18, -1),(19, -1),(26, -1)],[(21, -1),(22, -1),(25, -1)]]⟩
def vol1849 : Nat := 0x5b1b58954f7239c5b2300000000000000
def omit1849 : Nat := 0x0
def hints1849 : List Hint := []

theorem good1849 : p1849.checkHints (sample core1849 vol1849) omit1849 hints1849 = true := by decide +kernel

theorem pass1849 : p1849.ticks (sample core1849 vol1849) omit1849 = true := by apply Cruise.checkedWhole; decide +kernel

def core1854 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(18, -1)],[(18, -1)],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(12, -1),(13, -1)],[(23, -1)],[(21, -1),(23, -1)],[(14, -1),(15, -1),(20, -1)],[(16, -1),(17, -1),(23, -1)],[(19, -1),(20, -1),(22, -1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol1854 : Nat := 0x5b3a2299ef445f4bf37f0000000000000
def omit1854 : Nat := 0x0
def hints1854 : List Hint := []

theorem good1854 : p1854.checkHints (sample core1854 vol1854) omit1854 hints1854 = true := by decide +kernel

theorem pass1854 : p1854.ticks (sample core1854 vol1854) omit1854 = true := by apply Cruise.checkedWhole; decide +kernel

def core1861 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[(25, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(26, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(16, -1),(17, -1)],[(18, -1),(19, -1)],[(20, -1),(21, -1)],[(10, -1),(11, -1),(12, -1)],[(13, -1),(14, -1),(15, -1)]]⟩
def vol1861 : Nat := 0x5c044881e1f943f244540000000000000
def omit1861 : Nat := 0x0
def hints1861 : List Hint := []

theorem good1861 : p1861.checkHints (sample core1861 vol1861) omit1861 hints1861 = true := by decide +kernel

theorem pass1861 : p1861.ticks (sample core1861 vol1861) omit1861 = true := by apply Cruise.checkedWhole; decide +kernel

def core1862 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(26, -1)],[(26, -1)],[(25, -1)],[(25, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(25, -1),(26, -1)],[(19, -1),(20, -1),(24, -1)],[(17, -1),(18, -1),(24, -1)]]⟩
def vol1862 : Nat := 0x5c1f5f68e1b3278bcbcb0000000000000
def omit1862 : Nat := 0x0
def hints1862 : List Hint := []

theorem good1862 : p1862.checkHints (sample core1862 vol1862) omit1862 hints1862 = true := by decide +kernel

theorem pass1862 : p1862.ticks (sample core1862 vol1862) omit1862 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
