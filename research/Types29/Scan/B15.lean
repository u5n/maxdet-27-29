import Types29.Partitions
namespace Types29.Scalar

def page15 : List Shape := [⟨20,3,2,2,2⟩,
  ⟨19,4,2,2,2⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test15 : page15.all level1 = true := by decide +kernel

end Types29.Scalar
