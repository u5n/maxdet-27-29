import Six29.Tiles
namespace Six29.Scalar

def page27 : List Shape := [⟨11,10,4,2,1,1⟩,
  ⟨15,5,5,2,1,1⟩,
  ⟨14,6,5,2,1,1⟩,
  ⟨13,7,5,2,1,1⟩,
  ⟨12,8,5,2,1,1⟩,
  ⟨11,9,5,2,1,1⟩,
  ⟨10,10,5,2,1,1⟩,
  ⟨13,6,6,2,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test27 : page27.all level1 = true := by decide +kernel

end Six29.Scalar
