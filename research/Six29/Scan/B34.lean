import Six29.Tiles
namespace Six29.Scalar

def page34 : List Shape := [⟨18,3,3,2,2,1⟩,
  ⟨17,4,3,2,2,1⟩,
  ⟨16,5,3,2,2,1⟩,
  ⟨15,6,3,2,2,1⟩,
  ⟨14,7,3,2,2,1⟩,
  ⟨13,8,3,2,2,1⟩,
  ⟨12,9,3,2,2,1⟩,
  ⟨11,10,3,2,2,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test34 : page34.all level1 = true := by decide +kernel

end Six29.Scalar
