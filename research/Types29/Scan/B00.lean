import Types29.Partitions
namespace Types29.Scalar

def page00 : List Shape := [⟨25,1,1,1,1⟩,
  ⟨24,2,1,1,1⟩,
  ⟨23,3,1,1,1⟩,
  ⟨22,4,1,1,1⟩,
  ⟨21,5,1,1,1⟩,
  ⟨20,6,1,1,1⟩,
  ⟨19,7,1,1,1⟩,
  ⟨18,8,1,1,1⟩,
  ⟨17,9,1,1,1⟩,
  ⟨16,10,1,1,1⟩,
  ⟨15,11,1,1,1⟩,
  ⟨14,12,1,1,1⟩,
  ⟨13,13,1,1,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test00 : page00.all level1 = true := by decide +kernel

end Types29.Scalar
