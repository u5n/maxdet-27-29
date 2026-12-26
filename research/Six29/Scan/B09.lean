import Six29.Tiles
namespace Six29.Scalar

def page09 : List Shape := [⟨19,5,2,1,1,1⟩,
  ⟨18,6,2,1,1,1⟩,
  ⟨17,7,2,1,1,1⟩,
  ⟨16,8,2,1,1,1⟩,
  ⟨15,9,2,1,1,1⟩,
  ⟨14,10,2,1,1,1⟩,
  ⟨13,11,2,1,1,1⟩,
  ⟨12,12,2,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test09 : page09.all level1 = true := by decide +kernel

end Six29.Scalar
