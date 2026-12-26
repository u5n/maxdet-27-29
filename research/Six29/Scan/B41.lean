import Six29.Tiles
namespace Six29.Scalar

def page41 : List Shape := [⟨16,5,2,2,2,2⟩,
  ⟨15,6,2,2,2,2⟩,
  ⟨14,7,2,2,2,2⟩,
  ⟨13,8,2,2,2,2⟩,
  ⟨12,9,2,2,2,2⟩,
  ⟨11,10,2,2,2,2⟩,
  ⟨17,3,3,2,2,2⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test41 : page41.all level1 = true := by decide +kernel

end Six29.Scalar
