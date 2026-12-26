import Six29.Tiles
namespace Six29.Scalar

def page42 : List Shape := [⟨16,4,3,2,2,2⟩,
  ⟨15,5,3,2,2,2⟩,
  ⟨14,6,3,2,2,2⟩,
  ⟨13,7,3,2,2,2⟩,
  ⟨12,8,3,2,2,2⟩,
  ⟨11,9,3,2,2,2⟩,
  ⟨10,10,3,2,2,2⟩,
  ⟨15,4,4,2,2,2⟩,
  ⟨14,5,4,2,2,2⟩,
  ⟨13,6,4,2,2,2⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test42 : page42.all level1 = true := by decide +kernel

end Six29.Scalar
