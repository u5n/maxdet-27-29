import Six29.Tiles
namespace Six29.Scalar

def page49 : List Shape := [⟨8,5,5,5,3,3⟩,
  ⟨7,6,5,5,3,3⟩,
  ⟨6,6,6,5,3,3⟩,
  ⟨10,4,4,4,4,3⟩,
  ⟨9,5,4,4,4,3⟩,
  ⟨8,6,4,4,4,3⟩,
  ⟨7,7,4,4,4,3⟩,
  ⟨8,5,5,4,4,3⟩,
  ⟨7,6,5,4,4,3⟩,
  ⟨6,6,6,4,4,3⟩,
  ⟨7,5,5,5,4,3⟩,
  ⟨6,6,5,5,4,3⟩,
  ⟨6,5,5,5,5,3⟩,
  ⟨9,4,4,4,4,4⟩,
  ⟨8,5,4,4,4,4⟩,
  ⟨7,6,4,4,4,4⟩,
  ⟨7,5,5,4,4,4⟩,
  ⟨6,6,5,4,4,4⟩,
  ⟨6,5,5,5,4,4⟩,
  ⟨5,5,5,5,5,4⟩]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test49 : page49.all level1 = true := by decide +kernel

end Six29.Scalar
