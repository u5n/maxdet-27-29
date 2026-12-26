import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test345W0 : four 1 1 (-7) 1 (-3) (-11) = true := by decide +kernel
theorem test345W1 : four 1 1 (-7) 1 (-3) (-7) = true := by decide +kernel
theorem test345W2 : four 1 1 (-7) 1 (-3) (-3) = true := by decide +kernel
theorem test345W3 : four 1 1 (-7) 1 (-3) 1 = true := by decide +kernel
private theorem pool345W4 :
    pool ⟨1,1,1,1,1,1,-7,1,-3,5⟩ false = [⟨-3,1,1,1⟩,⟨1,-7,1,5⟩,⟨1,-7,9,1⟩,⟨1,-3,5,1⟩,⟨1,-3,5,9⟩,⟨1,1,-7,-3⟩,⟨1,1,1,1⟩,⟨1,1,9,5⟩,⟨1,5,-3,-7⟩,⟨1,5,-3,1⟩,⟨1,9,-7,1⟩,⟨1,9,1,-3⟩] := by decide +kernel
private theorem run345W4 :
    run 256 5 ⟨52,108,124,84,40,48,-204,52,-104,192⟩ [⟨1,1,1,1⟩,⟨1,1,-7,-3⟩,⟨1,-7,1,5⟩,⟨1,-3,5,1⟩] [⟨-3,1,1,1⟩,⟨1,-7,1,5⟩,⟨1,-7,9,1⟩,⟨1,-3,5,1⟩,⟨1,-3,5,9⟩,⟨1,1,-7,-3⟩,⟨1,1,1,1⟩,⟨1,1,9,5⟩,⟨1,5,-3,-7⟩,⟨1,5,-3,1⟩,⟨1,9,-7,1⟩,⟨1,9,1,-3⟩] = true := by decide +kernel
theorem test345W4 : four 1 1 (-7) 1 (-3) 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool345W4]
  exact run345W4

theorem test345W5 : four 1 1 (-7) 1 (-3) 9 = true := by decide +kernel
theorem test345W6 : four 1 1 (-7) 1 (-3) 13 = true := by decide +kernel
theorem checked345 : line 1 1 (-7) 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test345W0,test345W1,test345W2,test345W3,test345W4,test345W5,test345W6]
theorem checked106 : line (-3) (-3) 9 1 (-7) = true := by decide +kernel
theorem checked152 : line (-3) 1 (-7) 1 9 = true := by decide +kernel
theorem checked212 : line (-3) 1 13 (-3) (-3) = true := by decide +kernel
theorem checked265 : line 1 (-3) (-3) 1 13 = true := by decide +kernel
theorem checked317 : line 1 (-3) 13 1 (-3) = true := by decide +kernel
theorem checked405 : line 1 1 9 1 13 = true := by decide +kernel

end Pivot.Scalar
