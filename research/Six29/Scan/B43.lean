import Six29.Tiles
namespace Six29.Scalar

def page43 : List Shape := [⟨12,7,4,2,2,2⟩,
  ⟨11,8,4,2,2,2⟩,
  ⟨10,9,4,2,2,2⟩,
  ⟨13,5,5,2,2,2⟩,
  ⟨12,6,5,2,2,2⟩,
  ⟨11,7,5,2,2,2⟩,
  ⟨10,8,5,2,2,2⟩,
  ⟨9,9,5,2,2,2⟩,
  ⟨11,6,6,2,2,2⟩,
  ⟨10,7,6,2,2,2⟩,
  ⟨9,8,6,2,2,2⟩,
  ⟨9,7,7,2,2,2⟩,
  ⟨8,8,7,2,2,2⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test43 : page43.all level1 = true := by decide +kernel

end Six29.Scalar
