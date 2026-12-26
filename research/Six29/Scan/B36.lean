import Six29.Tiles
namespace Six29.Scalar

def page36 : List Shape := [⟨16,4,3,3,2,1⟩,
  ⟨15,5,3,3,2,1⟩,
  ⟨14,6,3,3,2,1⟩,
  ⟨13,7,3,3,2,1⟩,
  ⟨12,8,3,3,2,1⟩,
  ⟨11,9,3,3,2,1⟩,
  ⟨10,10,3,3,2,1⟩,
  ⟨15,4,4,3,2,1⟩,
  ⟨14,5,4,3,2,1⟩,
  ⟨13,6,4,3,2,1⟩,
  ⟨12,7,4,3,2,1⟩,
  ⟨11,8,4,3,2,1⟩,
  ⟨10,9,4,3,2,1⟩,
  ⟨13,5,5,3,2,1⟩,
  ⟨12,6,5,3,2,1⟩,
  ⟨11,7,5,3,2,1⟩,
  ⟨10,8,5,3,2,1⟩,
  ⟨9,9,5,3,2,1⟩,
  ⟨11,6,6,3,2,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test36 : page36.all level1 = true := by decide +kernel

end Six29.Scalar
