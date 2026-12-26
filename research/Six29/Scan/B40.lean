import Six29.Tiles
namespace Six29.Scalar

def page40 : List Shape := [⟨10,5,5,4,4,1⟩,
  ⟨9,6,5,4,4,1⟩,
  ⟨8,7,5,4,4,1⟩,
  ⟨8,6,6,4,4,1⟩,
  ⟨7,7,6,4,4,1⟩,
  ⟨9,5,5,5,4,1⟩,
  ⟨8,6,5,5,4,1⟩,
  ⟨7,7,5,5,4,1⟩,
  ⟨7,6,6,5,4,1⟩,
  ⟨6,6,6,6,4,1⟩,
  ⟨8,5,5,5,5,1⟩,
  ⟨7,6,5,5,5,1⟩,
  ⟨6,6,6,5,5,1⟩,
  ⟨19,2,2,2,2,2⟩,
  ⟨18,3,2,2,2,2⟩,
  ⟨17,4,2,2,2,2⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test40 : page40.all level1 = true := by decide +kernel

end Six29.Scalar
