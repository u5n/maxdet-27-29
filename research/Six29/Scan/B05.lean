import Six29.Tiles
namespace Six29.Scalar

def page05 : List Shape := [⟨18,7,1,1,1,1⟩,
  ⟨17,8,1,1,1,1⟩,
  ⟨16,9,1,1,1,1⟩,
  ⟨15,10,1,1,1,1⟩,
  ⟨14,11,1,1,1,1⟩,
  ⟨13,12,1,1,1,1⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test05 : page05.all level1 = true := by decide +kernel

end Six29.Scalar
