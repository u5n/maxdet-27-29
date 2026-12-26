import Types29.Partitions
namespace Types29.Scalar

def page01 : List Shape := [⟨23,2,2,1,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test01 : page01.all level1 = true := by decide +kernel

end Types29.Scalar
