import Six29.Tiles
namespace Six29.Scalar

def page26 : List Shape := [⟨16,5,4,2,1,1⟩,
  ⟨15,6,4,2,1,1⟩,
  ⟨14,7,4,2,1,1⟩,
  ⟨13,8,4,2,1,1⟩,
  ⟨12,9,4,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test26 : page26.all level1 = true := by decide +kernel

end Six29.Scalar
