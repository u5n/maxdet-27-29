import Six29.Tiles
namespace Six29.Scalar

def page21 : List Shape := [⟨19,3,3,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

def single21 : Shape := ⟨19,3,3,2,1,1⟩

theorem tile21_0 : tile single21 (-3) = true := by decide +kernel
theorem tile21_1 : tile single21 (1) = true := by decide +kernel
theorem tile21_2 : tile single21 (5) = true := by decide +kernel

theorem test21 : page21.all level1 = true := by
  apply tiles single21
  let s := single21
  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = [-3, 1, 5] := by unfold s; decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,tile21_0,tile21_1,tile21_2,Bool.and_self]

end Six29.Scalar
