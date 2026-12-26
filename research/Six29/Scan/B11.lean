import Six29.Tiles
namespace Six29.Scalar

def page11 : List Shape := [⟨13,9,4,1,1,1⟩,
  ⟨12,10,4,1,1,1⟩,
  ⟨11,11,4,1,1,1⟩,
  ⟨16,5,5,1,1,1⟩,
  ⟨15,6,5,1,1,1⟩,
  ⟨14,7,5,1,1,1⟩,
  ⟨13,8,5,1,1,1⟩,
  ⟨12,9,5,1,1,1⟩,
  ⟨11,10,5,1,1,1⟩,
  ⟨14,6,6,1,1,1⟩,
  ⟨13,7,6,1,1,1⟩,
  ⟨12,8,6,1,1,1⟩,
  ⟨11,9,6,1,1,1⟩,
  ⟨10,10,6,1,1,1⟩,
  ⟨12,7,7,1,1,1⟩,
  ⟨11,8,7,1,1,1⟩,
  ⟨10,9,7,1,1,1⟩,
  ⟨10,8,8,1,1,1⟩,
  ⟨9,9,8,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test11 : page11.all level1 = true := by decide +kernel

end Six29.Scalar
