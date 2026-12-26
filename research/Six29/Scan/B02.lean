import Six29.Tiles
namespace Six29.Scalar

def page02 : List Shape := [⟨22,3,1,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

def single02 : Shape := ⟨22,3,1,1,1,1⟩

theorem tile02_0 : tile single02 (-7) = true := by decide +kernel
theorem tile02_1 : tile single02 (-3) = true := by decide +kernel
theorem tile02_2 : tile single02 (1) = true := by decide +kernel
theorem tile02_3 : tile single02 (5) = true := by decide +kernel
theorem tile02_4 : tile single02 (9) = true := by decide +kernel

theorem test02 : page02.all level1 = true := by
  apply tiles single02
  let s := single02
  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = [-7, -3, 1, 5, 9] := by unfold s; decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,tile02_0,tile02_1,tile02_2,tile02_3,tile02_4,Bool.and_self]

end Six29.Scalar
