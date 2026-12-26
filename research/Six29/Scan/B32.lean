import Six29.Tiles
namespace Six29.Scalar

def page32 : List Shape := [⟨20,2,2,2,2,1⟩,
  ⟨19,3,2,2,2,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test32 : page32.all level1 = true := by decide +kernel

end Six29.Scalar
