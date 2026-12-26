import Cover.CruiseCorrect
import Cover.Packets.J012

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0597 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[(19, -1)],[(19, -1)],[(20, -1)],[(20, -1)],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(9, -1),(10, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(17, -1),(18, -1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol0597 : Nat := 0x5acfa42341762ed2ff5b0000000000000
def omit0597 : Nat := 0x0
def hints0597 : List Hint := []

theorem good0597 : p0597.checkHints (sample core0597 vol0597) omit0597 hints0597 = true := by decide +kernel

theorem pass0597 : p0597.ticks (sample core0597 vol0597) omit0597 = true := by apply Cruise.checkedWhole; decide +kernel

def core0621 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[(18, -1)],[(18, -1)],[(19, -1)],[(19, -1)],[(20, -1)],[(20, -1)],[(22, -1),(23, -1)],[(22, -1),(23, -1)],[(10, -1),(11, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(23, -1)],[(16, -1),(17, -1)],[(16, -1),(17, -1),(21, -1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol0621 : Nat := 0x59a8b82e5fc0c925a5e80000000000000
def omit0621 : Nat := 0x0
def hints0621 : List Hint := []

theorem good0621 : p0621.checkHints (sample core0621 vol0621) omit0621 hints0621 = true := by decide +kernel

theorem pass0621 : p0621.ticks (sample core0621 vol0621) omit0621 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
