import Types29.Partitions
namespace Types29.Scalar

def page14 : List Shape := [⟨9,9,5,5,1⟩,
  ⟨11,6,6,5,1⟩,
  ⟨10,7,6,5,1⟩,
  ⟨9,8,6,5,1⟩,
  ⟨9,7,7,5,1⟩,
  ⟨8,8,7,5,1⟩,
  ⟨10,6,6,6,1⟩,
  ⟨9,7,6,6,1⟩,
  ⟨8,8,6,6,1⟩,
  ⟨8,7,7,6,1⟩,
  ⟨7,7,7,7,1⟩,
  ⟨21,2,2,2,2⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test14 : page14.all level1 = true := by decide +kernel

end Types29.Scalar
