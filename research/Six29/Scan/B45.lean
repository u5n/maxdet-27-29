import Six29.Tiles
namespace Six29.Scalar

def page45 : List Shape := [⟨11,7,4,3,2,2⟩,
  ⟨10,8,4,3,2,2⟩,
  ⟨9,9,4,3,2,2⟩,
  ⟨12,5,5,3,2,2⟩,
  ⟨11,6,5,3,2,2⟩,
  ⟨10,7,5,3,2,2⟩,
  ⟨9,8,5,3,2,2⟩,
  ⟨10,6,6,3,2,2⟩,
  ⟨9,7,6,3,2,2⟩,
  ⟨8,8,6,3,2,2⟩,
  ⟨8,7,7,3,2,2⟩,
  ⟨13,4,4,4,2,2⟩,
  ⟨12,5,4,4,2,2⟩,
  ⟨11,6,4,4,2,2⟩,
  ⟨10,7,4,4,2,2⟩,
  ⟨9,8,4,4,2,2⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test45 : page45.all level1 = true := by decide +kernel

end Six29.Scalar
