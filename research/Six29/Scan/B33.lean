import Six29.Tiles
namespace Six29.Scalar

def page33 : List Shape := [⟨18,4,2,2,2,1⟩,
  ⟨17,5,2,2,2,1⟩,
  ⟨16,6,2,2,2,1⟩,
  ⟨15,7,2,2,2,1⟩,
  ⟨14,8,2,2,2,1⟩,
  ⟨13,9,2,2,2,1⟩,
  ⟨12,10,2,2,2,1⟩,
  ⟨11,11,2,2,2,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test33 : page33.all level1 = true := by decide +kernel

end Six29.Scalar
