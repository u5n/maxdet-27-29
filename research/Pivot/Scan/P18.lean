import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test362W0 : four 1 1 (-3) 1 9 (-11) = true := by decide +kernel
theorem test362W1 : four 1 1 (-3) 1 9 (-7) = true := by decide +kernel
private theorem pool362W2 :
    pool ⟨1,1,1,1,1,1,-3,1,9,-3⟩ false = [⟨1,-7,1,-7⟩,⟨1,-7,5,1⟩,⟨1,-3,1,-3⟩,⟨1,-3,9,-3⟩,⟨1,1,-3,9⟩,⟨1,1,1,1⟩,⟨1,1,5,-7⟩,⟨1,5,-7,5⟩,⟨1,5,1,5⟩,⟨1,9,-3,1⟩,⟨1,9,1,9⟩] := by decide +kernel
private theorem run362W2 :
    run 256 5 ⟨52,140,68,140,56,44,-96,56,300,-96⟩ [⟨1,1,1,1⟩,⟨1,1,-3,9⟩,⟨1,-3,1,-3⟩,⟨1,9,-3,1⟩] [⟨1,-7,1,-7⟩,⟨1,-7,5,1⟩,⟨1,-3,1,-3⟩,⟨1,-3,9,-3⟩,⟨1,1,-3,9⟩,⟨1,1,1,1⟩,⟨1,1,5,-7⟩,⟨1,5,-7,5⟩,⟨1,5,1,5⟩,⟨1,9,-3,1⟩,⟨1,9,1,9⟩] = true := by decide +kernel
theorem test362W2 : four 1 1 (-3) 1 9 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool362W2]
  exact run362W2

theorem test362W3 : four 1 1 (-3) 1 9 1 = true := by decide +kernel
theorem test362W4 : four 1 1 (-3) 1 9 5 = true := by decide +kernel
theorem test362W5 : four 1 1 (-3) 1 9 9 = true := by decide +kernel
theorem test362W6 : four 1 1 (-3) 1 9 13 = true := by decide +kernel
theorem checked362 : line 1 1 (-3) 1 9 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test362W0,test362W1,test362W2,test362W3,test362W4,test362W5,test362W6]
theorem checked028 : line (-3) (-3) (-11) (-3) (-11) = true := by decide +kernel
theorem checked034 : line (-3) (-3) (-11) (-3) 13 = true := by decide +kernel
theorem checked044 : line (-3) (-3) (-7) (-3) (-3) = true := by decide +kernel
theorem checked058 : line (-3) (-3) (-3) (-3) (-3) = true := by decide +kernel
theorem checked082 : line (-3) (-3) 1 1 9 = true := by decide +kernel
theorem checked120 : line (-3) (-3) 13 1 (-7) = true := by decide +kernel
theorem checked181 : line (-3) 1 1 1 13 = true := by decide +kernel
theorem checked227 : line 1 (-3) (-11) (-3) 1 = true := by decide +kernel
theorem checked286 : line 1 (-3) 5 (-3) 13 = true := by decide +kernel
theorem checked336 : line 1 1 (-7) (-3) (-11) = true := by decide +kernel
theorem checked005 : three (-3) (-3) 9 = true := by decide +kernel

end Pivot.Scalar
