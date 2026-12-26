import Types29.Partitions
namespace Types29.Scalar

def page06 : List Shape := [⟨20,4,3,1,1⟩,
  ⟨19,5,3,1,1⟩,
  ⟨18,6,3,1,1⟩,
  ⟨17,7,3,1,1⟩,
  ⟨16,8,3,1,1⟩,
  ⟨15,9,3,1,1⟩,
  ⟨14,10,3,1,1⟩,
  ⟨13,11,3,1,1⟩,
  ⟨12,12,3,1,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test06 : page06.all level1 = true := by decide +kernel

end Types29.Scalar
