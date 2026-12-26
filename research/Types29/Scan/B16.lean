import Types29.Partitions
namespace Types29.Scalar

def page16 : List Shape := [⟨18,5,2,2,2⟩,
  ⟨17,6,2,2,2⟩,
  ⟨16,7,2,2,2⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test16 : page16.all level1 = true := by decide +kernel

end Types29.Scalar
