import Cover.CruiseCorrect
import Cover.Packets.J120

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core5780 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(22, -1)],[(22, -1)],[(22, -1)],[(23, -1)],[(23, -1)],[(25, -1)],[(25, -1)],[(15, -1),(16, -1),(17, -1)],[(18, -1),(19, -1),(24, 1)],[(23, 1)],[(20, -1),(21, -1),(26, 1)],[(25, 1)]]⟩
def vol5780 : Nat := 0x5dac7d26ac9ed78829f00000000000000
def omit5780 : Nat := 0x2000000000000000000000
def hints5780 : List Hint := [0x7ffffc000003a349817d817d79898989898185858185858585858585858585858585857fffff6de97ffffe23f67fffff6de97ffffe23f67ffff9c7b1800005026b800005026b800005026b800005026b7ffffecb7980000154b180000154b17fffffaef2800002382a800002382a800002382a800002382a800002382a800002382a800002382a800002382a800002382a800002382a800002382a800002382a800002382a800002382a00000000000000010000000000000001000345a4001563d10055]

theorem good5780 : p5780.checkHints (sample core5780 vol5780) omit5780 hints5780 = true := by decide +kernel

theorem part5780_0 : segment p5780 (atSample p5780 core5780 vol5780) omit5780 0 3 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part5780_1 : segment p5780 (atSample p5780 core5780 vol5780) omit5780 3 4 = true := by apply Cruise.checkedSegment; decide +kernel
theorem last5780 : suffix p5780 (atSample p5780 core5780 vol5780) omit5780 7 = true := by apply Cruise.checkedSuffix; decide +kernel

theorem pass5780 : p5780.ticks (sample core5780 vol5780) omit5780 = true := assembled (segments part5780_0 (segments part5780_1 last5780))

end Upper29.Cover.Ends.Fast
