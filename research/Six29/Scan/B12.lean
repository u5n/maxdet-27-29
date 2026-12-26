import Six29.Tiles
namespace Six29.Scalar

def page12 : List Shape := [⟨21,2,2,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

def single12 : Shape := ⟨21,2,2,2,1,1⟩

theorem tile12_0 : tile single12 (-7) = true := by decide +kernel
theorem tile12_1 : tile single12 (-3) = true := by decide +kernel
theorem tile12_2 : tile single12 (1) = true := by decide +kernel
theorem tile12_3 : tile single12 (5) = true := by decide +kernel

theorem test12 : page12.all level1 = true := by
  apply tiles single12
  let s := single12
  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = [-7, -3, 1, 5] := by unfold s; decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,tile12_0,tile12_1,tile12_2,tile12_3,Bool.and_self]

end Six29.Scalar
