import Six29.Tiles
namespace Six29.Scalar

def page01 : List Shape := [⟨23,2,1,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

def single01 : Shape := ⟨23,2,1,1,1,1⟩

theorem tile01_0 : tile single01 (-11) = true := by decide +kernel
theorem tile01_1 : tile single01 (-7) = true := by decide +kernel
theorem tile01_2 : tile single01 (-3) = true := by decide +kernel
theorem tile01_3 : tile single01 (1) = true := by decide +kernel
theorem tile01_4 : tile single01 (5) = true := by decide +kernel
theorem tile01_5 : tile single01 (9) = true := by decide +kernel

theorem test01 : page01.all level1 = true := by
  apply tiles single01
  let s := single01
  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = [-11, -7, -3, 1, 5, 9] := by unfold s; decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,tile01_0,tile01_1,tile01_2,tile01_3,tile01_4,tile01_5,Bool.and_self]

end Six29.Scalar
