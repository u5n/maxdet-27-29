import Six29.Tiles
namespace Six29.Scalar

def page14 : List Shape := [⟨19,4,2,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

def single14 : Shape := ⟨19,4,2,2,1,1⟩

theorem tile14_0 : tile single14 (-3) = true := by decide +kernel
theorem tile14_1 : tile single14 (1) = true := by decide +kernel
theorem tile14_2 : tile single14 (5) = true := by decide +kernel

theorem test14 : page14.all level1 = true := by
  apply tiles single14
  let s := single14
  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = [-3, 1, 5] := by unfold s; decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,tile14_0,tile14_1,tile14_2,Bool.and_self]

end Six29.Scalar
