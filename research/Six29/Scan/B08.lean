import Six29.Tiles
namespace Six29.Scalar

def page08 : List Shape := [⟨20,4,2,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test08 : page08.all level1 = true := by decide +kernel

end Six29.Scalar
