import Six29.Tiles
namespace Six29.Scalar

def page24 : List Shape := [⟨15,7,3,2,1,1⟩,
  ⟨14,8,3,2,1,1⟩,
  ⟨13,9,3,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test24 : page24.all level1 = true := by decide +kernel

end Six29.Scalar
