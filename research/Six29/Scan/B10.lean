import Six29.Tiles
namespace Six29.Scalar

def page10 : List Shape := [⟨20,3,3,1,1,1⟩,
  ⟨19,4,3,1,1,1⟩,
  ⟨18,5,3,1,1,1⟩,
  ⟨17,6,3,1,1,1⟩,
  ⟨16,7,3,1,1,1⟩,
  ⟨15,8,3,1,1,1⟩,
  ⟨14,9,3,1,1,1⟩,
  ⟨13,10,3,1,1,1⟩,
  ⟨12,11,3,1,1,1⟩,
  ⟨18,4,4,1,1,1⟩,
  ⟨17,5,4,1,1,1⟩,
  ⟨16,6,4,1,1,1⟩,
  ⟨15,7,4,1,1,1⟩,
  ⟨14,8,4,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test10 : page10.all level1 = true := by decide +kernel

end Six29.Scalar
