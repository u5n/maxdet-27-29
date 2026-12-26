import Six29.Tiles
namespace Six29.Scalar

def page07 : List Shape := [⟨21,3,2,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

def single07 : Shape := ⟨21,3,2,1,1,1⟩

theorem tile07_0 : tile single07 (-7) = true := by decide +kernel
theorem tile07_1 : tile single07 (-3) = true := by decide +kernel
theorem tile07_2 : tile single07 (1) = true := by decide +kernel
theorem tile07_3 : tile single07 (5) = true := by decide +kernel

theorem test07 : page07.all level1 = true := by
  apply tiles single07
  let s := single07
  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = [-7, -3, 1, 5] := by unfold s; decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,tile07_0,tile07_1,tile07_2,tile07_3,Bool.and_self]

end Six29.Scalar
