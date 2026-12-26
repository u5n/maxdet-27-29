import Cover.CruiseCorrect
import Cover.Packets.J040

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core1932 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(17, -1),(18, -1)],[(19, -1),(20, -1),(26, 1)],[(25, 1)]]⟩
def vol1932 : Nat := 0x5c11b7f11a0ff57017840000000000000
def omit1932 : Nat := 0x0
def hints1932 : List Hint := []

theorem good1932 : p1932.checkHints (sample core1932 vol1932) omit1932 hints1932 = true := by decide +kernel

theorem pass1932 : p1932.ticks (sample core1932 vol1932) omit1932 = true := by apply Cruise.checkedWhole; decide +kernel

def core1939 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(23, -1)],[(23, -1)],[(23, -1)],[(20, -1)],[(20, -1)],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(14, -1),(15, -1)],[(16, -1),(17, -1)],[(18, -1),(19, -1)],[(11, -1),(12, -1),(13, -1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol1939 : Nat := 0x5c3ade3a853e696164680000000000000
def omit1939 : Nat := 0x0
def hints1939 : List Hint := []

theorem good1939 : p1939.checkHints (sample core1939 vol1939) omit1939 hints1939 = true := by decide +kernel

theorem pass1939 : p1939.ticks (sample core1939 vol1939) omit1939 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
