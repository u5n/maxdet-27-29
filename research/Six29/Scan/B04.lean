import Six29.Tiles
namespace Six29.Scalar

def page04 : List Shape := [⟨20,5,1,1,1,1⟩,
  ⟨19,6,1,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test04 : page04.all level1 = true := by decide +kernel

end Six29.Scalar
