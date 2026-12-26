import Types29.Partitions
namespace Types29.Scalar

def page17 : List Shape := [⟨15,8,2,2,2⟩,
  ⟨14,9,2,2,2⟩,
  ⟨13,10,2,2,2⟩,
  ⟨12,11,2,2,2⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test17 : page17.all level1 = true := by decide +kernel

end Types29.Scalar
