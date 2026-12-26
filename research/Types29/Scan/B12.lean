import Types29.Partitions
namespace Types29.Scalar

def page12 : List Shape := [⟨15,6,4,3,1⟩,
  ⟨14,7,4,3,1⟩,
  ⟨13,8,4,3,1⟩,
  ⟨12,9,4,3,1⟩,
  ⟨11,10,4,3,1⟩,
  ⟨15,5,5,3,1⟩,
  ⟨14,6,5,3,1⟩,
  ⟨13,7,5,3,1⟩,
  ⟨12,8,5,3,1⟩,
  ⟨11,9,5,3,1⟩,
  ⟨10,10,5,3,1⟩,
  ⟨13,6,6,3,1⟩,
  ⟨12,7,6,3,1⟩,
  ⟨11,8,6,3,1⟩,
  ⟨10,9,6,3,1⟩,
  ⟨11,7,7,3,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test12 : page12.all level1 = true := by decide +kernel

end Types29.Scalar
