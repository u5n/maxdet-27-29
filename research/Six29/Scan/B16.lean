import Six29.Tiles
namespace Six29.Scalar

def page16 : List Shape := [⟨17,6,2,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test16 : page16.all level1 = true := by decide +kernel

end Six29.Scalar
