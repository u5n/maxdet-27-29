import Types29.Partitions
namespace Types29.Scalar

def page03 : List Shape := [⟨21,4,2,1,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test03 : page03.all level1 = true := by decide +kernel

end Types29.Scalar
