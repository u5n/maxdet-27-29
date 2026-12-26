import Types29.Partitions
namespace Types29.Scalar

def page19 : List Shape := [⟨14,8,3,2,2⟩,
  ⟨13,9,3,2,2⟩,
  ⟨12,10,3,2,2⟩,
  ⟨11,11,3,2,2⟩,
  ⟨17,4,4,2,2⟩,
  ⟨16,5,4,2,2⟩,
  ⟨15,6,4,2,2⟩,
  ⟨14,7,4,2,2⟩,
  ⟨13,8,4,2,2⟩,
  ⟨12,9,4,2,2⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test19 : page19.all level1 = true := by decide +kernel

end Types29.Scalar
