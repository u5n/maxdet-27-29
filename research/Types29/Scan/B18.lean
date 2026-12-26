import Types29.Partitions
namespace Types29.Scalar

def page18 : List Shape := [⟨19,3,3,2,2⟩,
  ⟨18,4,3,2,2⟩,
  ⟨17,5,3,2,2⟩,
  ⟨16,6,3,2,2⟩,
  ⟨15,7,3,2,2⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test18 : page18.all level1 = true := by decide +kernel

end Types29.Scalar
