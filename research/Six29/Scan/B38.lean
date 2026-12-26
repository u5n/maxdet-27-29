import Six29.Tiles
namespace Six29.Scalar

def page38 : List Shape := [⟨12,7,3,3,3,1⟩,
  ⟨11,8,3,3,3,1⟩,
  ⟨10,9,3,3,3,1⟩,
  ⟨14,4,4,3,3,1⟩,
  ⟨13,5,4,3,3,1⟩,
  ⟨12,6,4,3,3,1⟩,
  ⟨11,7,4,3,3,1⟩,
  ⟨10,8,4,3,3,1⟩,
  ⟨9,9,4,3,3,1⟩,
  ⟨12,5,5,3,3,1⟩,
  ⟨11,6,5,3,3,1⟩,
  ⟨10,7,5,3,3,1⟩,
  ⟨9,8,5,3,3,1⟩,
  ⟨10,6,6,3,3,1⟩,
  ⟨9,7,6,3,3,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test38 : page38.all level1 = true := by decide +kernel

end Six29.Scalar
