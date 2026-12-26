import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

private theorem pool23 :
    pool ⟨1,1,1,1,1,1,-3,0,0,0⟩ true = [⟨-3,-7,-7,0⟩,⟨-3,1,1,0⟩,⟨1,-11,1,0⟩,⟨1,-7,1,0⟩,⟨1,-3,1,0⟩,⟨1,1,-11,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,1,13,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩,⟨1,13,1,0⟩] := by decide +kernel
private theorem run23 :
    run (-16) 6 ⟨51,59,59,28,47,47,-69,0,0,0⟩ [⟨1,1,1,0⟩,⟨1,1,-3,0⟩,⟨1,-3,1,0⟩] [⟨-3,-7,-7,0⟩,⟨-3,1,1,0⟩,⟨1,-11,1,0⟩,⟨1,-7,1,0⟩,⟨1,-3,1,0⟩,⟨1,1,-11,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,1,13,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩,⟨1,13,1,0⟩] = true := by decide +kernel
theorem checked023 : three 1 1 (-3) = true := by
  unfold three test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool23]
  exact run23


end Pivot.Scalar
