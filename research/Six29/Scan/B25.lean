import Six29.Tiles
namespace Six29.Scalar

def page25 : List Shape := [⟨12,10,3,2,1,1⟩,
  ⟨11,11,3,2,1,1⟩,
  ⟨17,4,4,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test25 : page25.all level1 = true := by decide +kernel

end Six29.Scalar
