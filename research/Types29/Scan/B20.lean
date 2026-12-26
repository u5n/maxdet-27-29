import Types29.Partitions
namespace Types29.Scalar

def page20 : List Shape := [⟨11,10,4,2,2⟩,
  ⟨15,5,5,2,2⟩,
  ⟨14,6,5,2,2⟩,
  ⟨13,7,5,2,2⟩,
  ⟨12,8,5,2,2⟩,
  ⟨11,9,5,2,2⟩,
  ⟨10,10,5,2,2⟩,
  ⟨13,6,6,2,2⟩,
  ⟨12,7,6,2,2⟩,
  ⟨11,8,6,2,2⟩,
  ⟨10,9,6,2,2⟩,
  ⟨11,7,7,2,2⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test20 : page20.all level1 = true := by decide +kernel

end Types29.Scalar
