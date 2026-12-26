import Cover.Subtask
import Cover.Packets.J001

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0059 : Raw := ⟨[[],[],[],[(4, -1)],[(3, -1)],[(6, -1)],[(5, -1)],[(8, -1)],[(7, -1)],[(10, -1)],[(9, -1)],[(12, -1)],[(11, -1)],[(14, -1)],[(13, -1)],[(16, -1)],[(15, -1)],[(18, -1)],[(17, -1)],[(20, -1)],[(19, -1)],[(22, 1)],[(21, 1)],[(24, 1)],[(23, 1)],[(26, 1)],[(25, 1)]]⟩
def vol0059 : Nat := 0x58dc2ea14000000000000000000000000
def omit0059 : Nat := 0x0
def hints0059 : List Hint := []

theorem good0059 : p0059.checkHints (sample core0059 vol0059) omit0059 hints0059 = true := by decide +kernel

theorem part0059_0 : segment p0059 (atSample p0059 core0059 vol0059) omit0059 0 64 = true := by decide +kernel
theorem last0059 : suffix p0059 (atSample p0059 core0059 vol0059) omit0059 64 = true := by decide +kernel

theorem pass0059 : p0059.ticks (sample core0059 vol0059) omit0059 = true := assembled (segments part0059_0 last0059)

end Upper29.Cover.Ends.Fast
