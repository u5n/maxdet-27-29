import Types29.Partitions
namespace Types29.Scalar

def page21 : List Shape := [⟨10,8,7,2,2⟩,
  ⟨9,9,7,2,2⟩,
  ⟨9,8,8,2,2⟩,
  ⟨18,3,3,3,2⟩,
  ⟨17,4,3,3,2⟩,
  ⟨16,5,3,3,2⟩,
  ⟨15,6,3,3,2⟩,
  ⟨14,7,3,3,2⟩,
  ⟨13,8,3,3,2⟩,
  ⟨12,9,3,3,2⟩,
  ⟨11,10,3,3,2⟩,
  ⟨16,4,4,3,2⟩,
  ⟨15,5,4,3,2⟩]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
theorem test21 : page21.all level1 = true := by decide +kernel

end Types29.Scalar
