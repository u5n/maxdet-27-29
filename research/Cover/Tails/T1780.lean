import Cover.CruiseCorrect
import Cover.Packets.J037

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core1780 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[(23, -1)],[(23, -1)],[(23, -1)],[(21, -1)],[(21, -1)],[(22, -1)],[(22, -1)],[(26, -1)],[(26, -1)],[(25, -1)],[(25, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(10, -1),(11, -1),(12, -1)],[(25, -1),(26, -1)],[(19, -1),(20, -1),(24, -1)],[(17, -1),(18, -1),(24, -1)]]⟩
def vol1780 : Nat := 0x5ad806da45e36a4f769c0000000000000
def omit1780 : Nat := 0x0
def hints1780 : List Hint := []

theorem good1780 : p1780.checkHints (sample core1780 vol1780) omit1780 hints1780 = true := by decide +kernel

theorem pass1780 : p1780.ticks (sample core1780 vol1780) omit1780 = true := by apply Cruise.checkedWhole; decide +kernel

def core1789 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[(23, -1)],[(23, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(21, -1),(22, -1)],[(21, -1),(22, -1)],[(19, -1),(20, -1),(26, -1)],[(19, -1),(20, -1),(26, -1)],[(13, -1),(14, -1)],[(15, -1),(16, -1)],[(17, -1),(18, -1),(26, -1)],[(21, -1),(22, -1),(25, -1)]]⟩
def vol1789 : Nat := 0x5b08f3a352562aa1008c0000000000000
def omit1789 : Nat := 0x1c0
def hints1789 : List Hint := [0x7fffbc0000132d8b856d8179858585858181818181818181818181818181818181818180007619ac7ffdb11b26800019c6837fff1ba9f48000d7a2ce8000d7a2ce8000ca83828000ca83827fffbed0dd7fffbed0dd800016e958800016e9587ffff29c1f7fffefdec28000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000107d5600000000000000010000000000000001017d7d710353b80d0006,0x7fffbc0000132d8b856d7981858585858181818181818181818181818181818181818180007619ac7ffdb11b267fff1ba9f4800019c6838000d7a2ce8000d7a2ce8000ca83828000ca83827fffbed0dd7fffbed0dd7ffff29c1f7fffefdec2800016e958800016e9588000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000133ab38000107d5600000000000000010000000000000001017d7d710353b80d0007,0x7fffba0000c385637d7d7d7d75898179797981818181857d7d7d7d7d7d7d7d7d7d7d7d7fffce9dd97fffb2b4f57fffe534c07fffe534c07fff51020980009f2dfb80002214417fff754e667fff8874727fff88747280002082a580002082a580002082a580002082a5800088b0b57fffdbeada7fffdbeada7fffdbeada7fffdbeada7fffdbeada7fffdbeada7fffdbeada7fffdbeada7fffdbeada7fffdbeada7fffdbeada7fffdbeada7ffffa00004fceb97b837b7b7f8b778387877f7f7f7f778383838383838383838383837fffb5e70b800045341c7fff8e17237fff8e17237fffd4e26a8000a2becc7fff63987c80003174de80007e131280007e13127fffd312fd7fffd312fd7fffd312fd7fffd312fd7fff5de82180002bc48380002bc48380002bc48380002bc48380002bc48380002bc48380002bc48380002bc48380002bc48380002bc48380002bc48380002bc483000000000000000100000004000000110018abbc001dd1fd0008]

theorem good1789 : p1789.checkHints (sample core1789 vol1789) omit1789 hints1789 = true := by decide +kernel

theorem pass1789 : p1789.ticks (sample core1789 vol1789) omit1789 = true := by apply Cruise.checkedWhole; decide +kernel

def core1792 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(18, -1)],[(18, -1)],[(19, -1)],[(19, -1)],[(23, -1)],[(23, -1)],[(12, -1),(13, -1)],[(14, -1),(15, -1)],[(25, -1)],[(24, -1)],[(24, -1),(25, -1)],[(16, -1),(17, -1),(26, -1)],[(21, -1),(22, -1),(26, -1)],[(20, -1),(22, -1),(26, -1)],[(23, -1),(24, -1),(25, -1)]]⟩
def vol1792 : Nat := 0x5b16154c2def8f8117000000000000000
def omit1792 : Nat := 0x0
def hints1792 : List Hint := []

theorem good1792 : p1792.checkHints (sample core1792 vol1792) omit1792 hints1792 = true := by decide +kernel

theorem pass1792 : p1792.ticks (sample core1792 vol1792) omit1792 = true := by apply Cruise.checkedWhole; decide +kernel

def core1809 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[(18, -1)],[(18, -1)],[(24, -1)],[(24, -1)],[(25, -1)],[(25, -1)],[(12, -1),(13, -1)],[(26, -1)],[(21, -1),(22, -1)],[(20, -1),(24, -1)],[(20, -1),(26, -1)],[(25, -1),(26, -1)],[(14, -1),(15, -1),(21, -1)],[(16, -1),(17, -1),(23, -1)],[(19, -1),(22, -1),(23, -1)]]⟩
def vol1809 : Nat := 0x5b05e782d637e4de698f0000000000000
def omit1809 : Nat := 0x0
def hints1809 : List Hint := []

theorem good1809 : p1809.checkHints (sample core1809 vol1809) omit1809 hints1809 = true := by decide +kernel

theorem pass1809 : p1809.ticks (sample core1809 vol1809) omit1809 = true := by apply Cruise.checkedWhole; decide +kernel

end Upper29.Cover.Ends.Fast
