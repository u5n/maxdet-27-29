import Six29.Tiles
namespace Six29.Scalar

def page03 : List Shape := [⟨21,4,1,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test03 : page03.all level1 = true := by decide +kernel

end Six29.Scalar
