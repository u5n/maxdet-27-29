import Types29.Partitions
namespace Types29.Scalar

def page08 : List Shape := [⟨21,3,2,2,1⟩,
  ⟨20,4,2,2,1⟩,
  ⟨19,5,2,2,1⟩,
  ⟨18,6,2,2,1⟩,
  ⟨17,7,2,2,1⟩,
  ⟨16,8,2,2,1⟩,
  ⟨15,9,2,2,1⟩,
  ⟨14,10,2,2,1⟩,
  ⟨13,11,2,2,1⟩,
  ⟨12,12,2,2,1⟩,
  ⟨20,3,3,2,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test08 : page08.all level1 = true := by decide +kernel

end Types29.Scalar
