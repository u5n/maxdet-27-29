import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

private theorem pool22 :
    pool ⟨1,1,1,1,1,1,-7,0,0,0⟩ true = [⟨-3,1,5,0⟩,⟨-3,5,1,0⟩,⟨1,-11,1,0⟩,⟨1,-7,1,0⟩,⟨1,-3,1,0⟩,⟨1,1,-11,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩] := by decide +kernel
private theorem run22 :
    run (-64) 6 ⟨51,99,99,28,43,43,-189,0,0,0⟩ [⟨1,1,1,0⟩,⟨1,1,-7,0⟩,⟨1,-7,1,0⟩] [⟨-3,1,5,0⟩,⟨-3,5,1,0⟩,⟨1,-11,1,0⟩,⟨1,-7,1,0⟩,⟨1,-3,1,0⟩,⟨1,1,-11,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩] = true := by decide +kernel
theorem checked022 : three 1 1 (-7) = true := by
  unfold three test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool22]
  exact run22

theorem checked342 : line 1 1 (-7) (-3) 13 = true := by decide +kernel
theorem checked001 : three (-3) (-3) (-7) = true := by decide +kernel
theorem checked016 : three 1 (-3) (-3) = true := by decide +kernel

end Pivot.Scalar
