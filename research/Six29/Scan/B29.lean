import Six29.Tiles
namespace Six29.Scalar

def page29 : List Shape := [⟨17,4,3,3,1,1⟩,
  ⟨16,5,3,3,1,1⟩,
  ⟨15,6,3,3,1,1⟩,
  ⟨14,7,3,3,1,1⟩,
  ⟨13,8,3,3,1,1⟩,
  ⟨12,9,3,3,1,1⟩,
  ⟨11,10,3,3,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test29 : page29.all level1 = true := by decide +kernel

end Six29.Scalar
