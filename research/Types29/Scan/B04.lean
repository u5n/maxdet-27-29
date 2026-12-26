import Types29.Partitions
namespace Types29.Scalar

def page04 : List Shape := [⟨20,5,2,1,1⟩,
  ⟨19,6,2,1,1⟩,
  ⟨18,7,2,1,1⟩,
  ⟨17,8,2,1,1⟩,
  ⟨16,9,2,1,1⟩,
  ⟨15,10,2,1,1⟩,
  ⟨14,11,2,1,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test04 : page04.all level1 = true := by decide +kernel

end Types29.Scalar
