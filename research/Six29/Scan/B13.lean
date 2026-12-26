import Six29.Tiles
namespace Six29.Scalar

def page13 : List Shape := [⟨20,3,2,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

def single13 : Shape := ⟨20,3,2,2,1,1⟩

theorem tile13_0 : tile single13 (-7) = true := by decide +kernel
theorem tile13_1 : tile single13 (-3) = true := by decide +kernel
theorem tile13_2 : tile single13 (1) = true := by decide +kernel
theorem tile13_3 : tile single13 (5) = true := by decide +kernel

theorem test13 : page13.all level1 = true := by
  apply tiles single13
  let s := single13
  have eq : rangeFor s s.b s.c s.a s.d s.e s.f = [-7, -3, 1, 5] := by unfold s; decide +kernel
  rw [eq]
  simp only [List.all_cons,List.all_nil,tile13_0,tile13_1,tile13_2,tile13_3,Bool.and_self]

end Six29.Scalar
