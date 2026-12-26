import Six29.Tiles
namespace Six29.Scalar

def page06 : List Shape := [⟨22,2,2,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

def single06 : Shape := ⟨22,2,2,1,1,1⟩

theorem tile06_0 : tile single06 (-7) = true := by decide +kernel
theorem tile06_1 : tile single06 (-3) = true := by decide +kernel
theorem tile06_2 : tile single06 (1) = true := by decide +kernel
theorem tile06_3 : tile single06 (5) = true := by decide +kernel

theorem test06 : page06.all level1 = true := by
  apply tiles single06
  let s := single06
  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = [-7, -3, 1, 5] := by unfold s; decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,tile06_0,tile06_1,tile06_2,tile06_3,Bool.and_self]

end Six29.Scalar
