import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

private theorem pool26 :
    pool ⟨1,1,1,1,1,1,9,0,0,0⟩ true = [⟨1,-11,1,0⟩,⟨1,-7,1,0⟩,⟨1,-3,1,0⟩,⟨1,1,-11,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩] := by decide +kernel
private theorem run26 :
    run (-64) 6 ⟨51,131,131,28,59,59,291,0,0,0⟩ [⟨1,1,1,0⟩,⟨1,1,9,0⟩,⟨1,9,1,0⟩] [⟨1,-11,1,0⟩,⟨1,-7,1,0⟩,⟨1,-3,1,0⟩,⟨1,1,-11,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩] = true := by decide +kernel
theorem checked026 : three 1 1 9 = true := by
  unfold three test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool26]
  exact run26

theorem checked171 : line (-3) 1 1 (-3) 1 = true := by decide +kernel
theorem checked086 : line (-3) (-3) 5 (-3) (-3) = true := by decide +kernel
theorem checked124 : line (-3) (-3) 13 1 9 = true := by decide +kernel
theorem checked185 : line (-3) 1 5 (-3) 1 = true := by decide +kernel
theorem checked231 : line 1 (-3) (-11) 1 (-11) = true := by decide +kernel
theorem checked294 : line 1 (-3) 9 (-3) (-11) = true := by decide +kernel
theorem checked356 : line 1 1 (-3) (-3) 13 = true := by decide +kernel
theorem checked006 : three (-3) (-3) 13 = true := by decide +kernel

end Pivot.Scalar
