import Six29.Tiles
namespace Six29.Scalar

def page23 : List Shape := [⟨17,5,3,2,1,1⟩,
  ⟨16,6,3,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test23 : page23.all level1 = true := by decide +kernel

end Six29.Scalar
