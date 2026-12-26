import Six29.Tiles
namespace Six29.Scalar

def page00 : List Shape := [⟨24,1,1,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

def single00 : Shape := ⟨24,1,1,1,1,1⟩

theorem tile00_0 : tile single00 (-15) = true := by decide +kernel
theorem tile00_1 : tile single00 (-11) = true := by decide +kernel
theorem tile00_2 : tile single00 (-7) = true := by decide +kernel
theorem tile00_3 : tile single00 (-3) = true := by decide +kernel
theorem tile00_4 : tile single00 (1) = true := by decide +kernel
theorem tile00_5 : tile single00 (5) = true := by decide +kernel
theorem tile00_6 : tile single00 (9) = true := by decide +kernel
theorem tile00_7 : tile single00 (13) = true := by decide +kernel

theorem test00 : page00.all level1 = true := by
  apply tiles single00
  let s := single00
  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = [-15, -11, -7, -3, 1, 5, 9, 13] := by unfold s; decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,tile00_0,tile00_1,tile00_2,tile00_3,tile00_4,tile00_5,tile00_6,tile00_7,Bool.and_self]

end Six29.Scalar
