import Cover.Subtask
import Cover.Packets.J000

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core0047 : Raw := ⟨[[],[],[],[(4, -1)],[(3, -1)],[(6, -1)],[(5, -1)],[(8, -1)],[(7, -1)],[(10, -1)],[(9, -1)],[(12, -1)],[(11, -1)],[(14, -1)],[(13, -1)],[(16, -1)],[(15, -1)],[(18, -1)],[(17, -1)],[(20, -1)],[(19, -1)],[(22, -1)],[(21, -1)],[(24, -1)],[(23, -1),(25, -1)],[(24, -1),(26, 1)],[(25, 1)]]⟩
def vol0047 : Nat := 0x594399ca6500000000000000000000000
def omit0047 : Nat := 0x0
def hints0047 : List Hint := []

theorem good0047 : p0047.checkHints (sample core0047 vol0047) omit0047 hints0047 = true := by decide +kernel

theorem part0047_0 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 0 17 = true := by decide +kernel
theorem part0047_1 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 17 17 = true := by decide +kernel
theorem part0047_2 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 34 17 = true := by decide +kernel
theorem part0047_3 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 51 17 = true := by decide +kernel
theorem part0047_4 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 68 17 = true := by decide +kernel
theorem part0047_5 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 85 17 = true := by decide +kernel
theorem part0047_6 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 102 17 = true := by decide +kernel
theorem part0047_7 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 119 17 = true := by decide +kernel
theorem part0047_8 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 136 17 = true := by decide +kernel
theorem part0047_9 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 153 17 = true := by decide +kernel
theorem part0047_10 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 170 23 = true := by decide +kernel
theorem part0047_11 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 193 33 = true := by decide +kernel
theorem part0047_12 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 226 33 = true := by decide +kernel
theorem part0047_13 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 259 33 = true := by decide +kernel
theorem part0047_14 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 292 33 = true := by decide +kernel
theorem part0047_15 : segment p0047 (atSample p0047 core0047 vol0047) omit0047 325 33 = true := by decide +kernel
theorem last0047 : suffix p0047 (atSample p0047 core0047 vol0047) omit0047 358 = true := by decide +kernel

theorem pass0047 : p0047.ticks (sample core0047 vol0047) omit0047 = true := assembled (segments part0047_0 (segments part0047_1 (segments part0047_2 (segments part0047_3 (segments part0047_4 (segments part0047_5 (segments part0047_6 (segments part0047_7 (segments part0047_8 (segments part0047_9 (segments part0047_10 (segments part0047_11 (segments part0047_12 (segments part0047_13 (segments part0047_14 (segments part0047_15 last0047))))))))))))))))

end Upper29.Cover.Ends.Fast
