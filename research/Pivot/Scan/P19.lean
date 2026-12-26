import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test401W0 : four 1 1 9 1 (-3) (-11) = true := by decide +kernel
theorem test401W1 : four 1 1 9 1 (-3) (-7) = true := by decide +kernel
private theorem pool401W2 :
    pool ⟨1,1,1,1,1,1,9,1,-3,-3⟩ false = [⟨1,-7,-7,1⟩,⟨1,-7,1,5⟩,⟨1,-3,-3,1⟩,⟨1,-3,-3,9⟩,⟨1,1,-7,5⟩,⟨1,1,1,1⟩,⟨1,1,9,-3⟩,⟨1,5,5,-7⟩,⟨1,5,5,1⟩,⟨1,9,1,-3⟩,⟨1,9,9,1⟩] := by decide +kernel
private theorem run401W2 :
    run 256 5 ⟨52,140,140,68,56,56,300,44,-96,-96⟩ [⟨1,1,1,1⟩,⟨1,1,9,-3⟩,⟨1,9,1,-3⟩,⟨1,-3,-3,1⟩] [⟨1,-7,-7,1⟩,⟨1,-7,1,5⟩,⟨1,-3,-3,1⟩,⟨1,-3,-3,9⟩,⟨1,1,-7,5⟩,⟨1,1,1,1⟩,⟨1,1,9,-3⟩,⟨1,5,5,-7⟩,⟨1,5,5,1⟩,⟨1,9,1,-3⟩,⟨1,9,9,1⟩] = true := by decide +kernel
theorem test401W2 : four 1 1 9 1 (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool401W2]
  exact run401W2

theorem test401W3 : four 1 1 9 1 (-3) 1 = true := by decide +kernel
theorem test401W4 : four 1 1 9 1 (-3) 5 = true := by decide +kernel
theorem test401W5 : four 1 1 9 1 (-3) 9 = true := by decide +kernel
theorem test401W6 : four 1 1 9 1 (-3) 13 = true := by decide +kernel
theorem checked401 : line 1 1 9 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test401W0,test401W1,test401W2,test401W3,test401W4,test401W5,test401W6]
theorem checked014 : three 1 (-3) (-11) = true := by decide +kernel
theorem checked035 : line (-3) (-3) (-11) 1 (-11) = true := by decide +kernel
theorem checked045 : line (-3) (-3) (-7) (-3) 1 = true := by decide +kernel
theorem checked060 : line (-3) (-3) (-3) (-3) 5 = true := by decide +kernel
theorem checked084 : line (-3) (-3) 5 (-3) (-11) = true := by decide +kernel
theorem checked122 : line (-3) (-3) 13 1 1 = true := by decide +kernel
theorem checked183 : line (-3) 1 5 (-3) (-7) = true := by decide +kernel
theorem checked229 : line 1 (-3) (-11) (-3) 9 = true := by decide +kernel
theorem checked290 : line 1 (-3) 5 1 1 = true := by decide +kernel
theorem checked346 : line 1 1 (-7) 1 1 = true := by decide +kernel
theorem checked002 : three (-3) (-3) (-3) = true := by decide +kernel

end Pivot.Scalar
