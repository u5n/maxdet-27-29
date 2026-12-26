import Six29.Tiles
namespace Six29.Scalar

def page19 : List Shape := [⟨14,9,2,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test19 : page19.all level1 = true := by decide +kernel

end Six29.Scalar
