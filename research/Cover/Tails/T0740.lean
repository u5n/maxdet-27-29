import Cover.CruiseCorrect
import Cover.Packets.J015

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0740 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[(26, -1)],[(26, -1)],[(26, -1)],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(21, -1),(22, -1)],[(21, -1),(22, -1)],[(19, -1),(20, -1)],[(19, -1),(20, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(17, -1),(18, -1)],[(10, -1),(11, -1),(12, -1)]]⟩
def vol0740 : Nat := 0x5aa9299569fa2c15889c0000000000000
def omit0740 : Nat := 0x0
def hints0740 : List Hint := []

theorem good0740 : p0740.checkHints (sample core0740 vol0740) omit0740 hints0740 = true := by decide +kernel

theorem pass0740 : p0740.ticks (sample core0740 vol0740) omit0740 = true := by apply Cruise.checkedWhole; decide +kernel

def core0742 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(25, -1)],[(25, -1)],[(24, -1),(26, -1)],[(24, -1),(26, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(19, -1),(20, -1)],[(17, -1),(18, -1),(26, -1)],[(19, -1),(20, -1),(25, -1)]]⟩
def vol0742 : Nat := 0x5ad83bd467350dcd75500000000000000
def omit0742 : Nat := 0x0
def hints0742 : List Hint := []

theorem good0742 : p0742.checkHints (sample core0742 vol0742) omit0742 hints0742 = true := by decide +kernel

theorem pass0742 : p0742.ticks (sample core0742 vol0742) omit0742 = true := by apply Cruise.checkedWhole; decide +kernel

def core0744 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(26, -1)],[(26, -1)],[(21, -1),(22, -1)],[(21, -1),(22, -1)],[(19, -1),(20, -1)],[(19, -1),(20, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(17, -1),(18, -1)]]⟩
def vol0744 : Nat := 0x5bef7d549cd5895bbccb0000000000000
def omit0744 : Nat := 0x0
def hints0744 : List Hint := []

theorem good0744 : p0744.checkHints (sample core0744 vol0744) omit0744 hints0744 = true := by decide +kernel

theorem pass0744 : p0744.ticks (sample core0744 vol0744) omit0744 = true := by apply Cruise.checkedWhole; decide +kernel

def core0750 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(19, -1),(20, -1)],[(19, -1),(20, -1)],[(17, -1),(18, -1)],[(17, -1),(18, -1)],[(11, -1),(12, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol0750 : Nat := 0x5ae225a29976ef8d686b0000000000000
def omit0750 : Nat := 0x0
def hints0750 : List Hint := []

theorem good0750 : p0750.checkHints (sample core0750 vol0750) omit0750 hints0750 = true := by decide +kernel

theorem pass0750 : p0750.ticks (sample core0750 vol0750) omit0750 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
