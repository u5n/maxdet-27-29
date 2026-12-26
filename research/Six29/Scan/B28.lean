import Six29.Tiles
namespace Six29.Scalar

def page28 : List Shape := [⟨12,7,6,2,1,1⟩,
  ⟨11,8,6,2,1,1⟩,
  ⟨10,9,6,2,1,1⟩,
  ⟨11,7,7,2,1,1⟩,
  ⟨10,8,7,2,1,1⟩,
  ⟨9,9,7,2,1,1⟩,
  ⟨9,8,8,2,1,1⟩,
  ⟨18,3,3,3,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test28 : page28.all level1 = true := by decide +kernel

end Six29.Scalar
