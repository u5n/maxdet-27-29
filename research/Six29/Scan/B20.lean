import Six29.Tiles
namespace Six29.Scalar

def page20 : List Shape := [⟨13,10,2,2,1,1⟩,
  ⟨12,11,2,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test20 : page20.all level1 = true := by decide +kernel

end Six29.Scalar
