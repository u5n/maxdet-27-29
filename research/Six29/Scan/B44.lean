import Six29.Tiles
namespace Six29.Scalar

def page44 : List Shape := [⟨16,3,3,3,2,2⟩,
  ⟨15,4,3,3,2,2⟩,
  ⟨14,5,3,3,2,2⟩,
  ⟨13,6,3,3,2,2⟩,
  ⟨12,7,3,3,2,2⟩,
  ⟨11,8,3,3,2,2⟩,
  ⟨10,9,3,3,2,2⟩,
  ⟨14,4,4,3,2,2⟩,
  ⟨13,5,4,3,2,2⟩,
  ⟨12,6,4,3,2,2⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test44 : page44.all level1 = true := by decide +kernel

end Six29.Scalar
