import Types29.Partitions
namespace Types29.Scalar

def page02 : List Shape := [⟨22,3,2,1,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test02 : page02.all level1 = true := by decide +kernel

end Types29.Scalar
