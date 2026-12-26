import Types29.Partitions
namespace Types29.Scalar

def page10 : List Shape := [⟨19,3,3,3,1⟩,
  ⟨18,4,3,3,1⟩,
  ⟨17,5,3,3,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test10 : page10.all level1 = true := by decide +kernel

end Types29.Scalar
