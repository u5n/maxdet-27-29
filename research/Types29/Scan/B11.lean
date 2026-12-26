import Types29.Partitions
namespace Types29.Scalar

def page11 : List Shape := [⟨16,6,3,3,1⟩,
  ⟨15,7,3,3,1⟩,
  ⟨14,8,3,3,1⟩,
  ⟨13,9,3,3,1⟩,
  ⟨12,10,3,3,1⟩,
  ⟨11,11,3,3,1⟩,
  ⟨17,4,4,3,1⟩,
  ⟨16,5,4,3,1⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test11 : page11.all level1 = true := by decide +kernel

end Types29.Scalar
