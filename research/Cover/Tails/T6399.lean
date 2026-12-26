import Cover.CruiseCorrect
import Cover.Packets.J133

namespace Upper29.Cover.Ends.Fast
set_option maxHeartbeats 160000000
set_option maxRecDepth 24000

def core6399 : Raw := ⟨[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(22, -1)],[(22, -1)],[(20, -1),(21, -1)],[(24, -1),(26, 1)],[(23, -1),(25, 1)],[(24, 1),(26, -1)],[(23, 1),(25, -1)]]⟩
def vol6399 : Nat := 0x6193950a3d34832c914f0000000000000
def omit6399 : Nat := 0x70000000000000000000000000000000c000000000000000000000000000000000000
def hints6399 : List Hint := [0x8000020000001bf47f7f87878783838787877f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7fffffc1ff7fffffc1ff800000a3c1800000a3c180000098d98000004ab58000004ab5800000877f800000877f800000877f7fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde41000000000000000100000000000000010001edba0002425f0092,0x8000020000001bf487877f7f8783838787877f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f800000a3c1800000a3c17fffffc1ff7fffffc1ff80000098d98000004ab58000004ab5800000877f800000877f800000877f7fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde417fffffde41000000000000000100000000000000010001edba0002425f0093,0x7ffffe0000000060877f877f7f7f778787877f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f8000001c757ffffffbb38000001c757ffffffbb37ffffff5517ffffffa3a7fffffd9788000001c758000001c758000001c757ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb30000000000000001000000000000000100000908000072770110,0x7ffffe00000000607f877f877f7f778787877f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7ffffffbb38000001c757ffffffbb38000001c757ffffff5517ffffffa3a7fffffd9788000001c758000001c758000001c757ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb30000000000000001000000000000000100000908000072770111,0x7ffffe00000000607f7f7f7f7f7f7787878787877f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffff5517ffffffa3a7fffffd9788000001c758000001c758000001c758000001c758000001c757ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb37ffffffbb30000000000000001000000000000000100000908000072770112]

theorem good6399 : p6399.checkHints (sample core6399 vol6399) omit6399 hints6399 = true := by decide +kernel

theorem part6399_0 : segment p6399 (atSample p6399 core6399 vol6399) omit6399 0 1 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part6399_1 : segment p6399 (atSample p6399 core6399 vol6399) omit6399 1 3 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part6399_2 : segment p6399 (atSample p6399 core6399 vol6399) omit6399 4 7 = true := by apply Cruise.checkedSegment; decide +kernel
theorem part6399_3 : segment p6399 (atSample p6399 core6399 vol6399) omit6399 11 18 = true := by apply Cruise.checkedSegment; decide +kernel
theorem last6399 : suffix p6399 (atSample p6399 core6399 vol6399) omit6399 29 = true := by apply Cruise.checkedSuffix; decide +kernel

theorem pass6399 : p6399.ticks (sample core6399 vol6399) omit6399 = true := assembled (segments part6399_0 (segments part6399_1 (segments part6399_2 (segments part6399_3 last6399))))

end Upper29.Cover.Ends.Fast
