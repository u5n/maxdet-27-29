import Six29.Tiles
namespace Six29.Scalar

def page22 : List Shape := [⟨18,4,3,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test22 : page22.all level1 = true := by decide +kernel

end Six29.Scalar
