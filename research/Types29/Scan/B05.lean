import Types29.Partitions
namespace Types29.Scalar

def page05 : List Shape := [⟨13,12,2,1,1⟩,
  ⟨21,3,3,1,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test05 : page05.all level1 = true := by decide +kernel

end Types29.Scalar
