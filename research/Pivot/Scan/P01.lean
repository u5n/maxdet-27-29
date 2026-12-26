import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test361W0 : four 1 1 (-3) 1 5 (-11) = true := by decide +kernel
private theorem pool361W1 :
    pool ⟨1,1,1,1,1,1,-3,1,5,-7⟩ false = [⟨-3,1,1,1⟩,⟨1,-7,5,-3⟩,⟨1,-3,1,-7⟩,⟨1,-3,9,1⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,-7,1⟩,⟨1,5,1,9⟩,⟨1,9,-3,5⟩] := by decide +kernel
private theorem run361W1 :
    run 256 5 ⟨52,84,108,124,52,40,-104,48,192,-204⟩ [⟨1,1,1,1⟩,⟨1,1,-3,5⟩,⟨1,-3,1,-7⟩,⟨1,5,-7,1⟩] [⟨-3,1,1,1⟩,⟨1,-7,5,-3⟩,⟨1,-3,1,-7⟩,⟨1,-3,9,1⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,-7,1⟩,⟨1,5,1,9⟩,⟨1,9,-3,5⟩] = true := by decide +kernel
theorem test361W1 : four 1 1 (-3) 1 5 (-7) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool361W1]
  exact run361W1

private theorem pool361W2 :
    pool ⟨1,1,1,1,1,1,-3,1,5,-3⟩ false = [⟨-3,-7,-7,-3⟩,⟨-3,-7,-3,1⟩,⟨-3,-3,-7,-7⟩,⟨-3,-3,-3,5⟩,⟨-3,-3,1,1⟩,⟨-3,-3,5,-3⟩,⟨-3,1,-3,-7⟩,⟨-3,1,1,-3⟩,⟨-3,5,-3,-3⟩,⟨1,-7,1,-7⟩,⟨1,-7,9,1⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,1⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,-3,1⟩,⟨1,5,1,5⟩,⟨1,9,-7,1⟩,⟨1,9,1,9⟩] := by decide +kernel
private theorem run361W2 :
    run 128 5 ⟨52,84,68,84,52,44,-84,52,180,-84⟩ [⟨1,1,1,1⟩,⟨1,1,-3,5⟩,⟨1,-3,1,-3⟩,⟨1,5,-3,1⟩] [⟨-3,-7,-7,-3⟩,⟨-3,-7,-3,1⟩,⟨-3,-3,-7,-7⟩,⟨-3,-3,-3,5⟩,⟨-3,-3,1,1⟩,⟨-3,-3,5,-3⟩,⟨-3,1,-3,-7⟩,⟨-3,1,1,-3⟩,⟨-3,5,-3,-3⟩,⟨1,-7,1,-7⟩,⟨1,-7,9,1⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,1⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,-3,1⟩,⟨1,5,1,5⟩,⟨1,9,-7,1⟩,⟨1,9,1,9⟩] = true := by decide +kernel
theorem test361W2 : four 1 1 (-3) 1 5 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool361W2]
  exact run361W2

theorem test361W3 : four 1 1 (-3) 1 5 1 = true := by decide +kernel
private theorem pool361W4 :
    pool ⟨1,1,1,1,1,1,-3,1,5,5⟩ false = [⟨1,-7,-7,1⟩,⟨1,-7,1,9⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,5⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,1,-3⟩,⟨1,5,5,1⟩,⟨1,9,1,-7⟩] := by decide +kernel
private theorem run361W4 :
    run (-128) 5 ⟨52,84,84,100,52,52,-44,60,156,156⟩ [⟨1,1,1,1⟩,⟨1,1,-3,5⟩,⟨1,-3,1,5⟩,⟨1,5,5,1⟩] [⟨1,-7,-7,1⟩,⟨1,-7,1,9⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,5⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,1,-3⟩,⟨1,5,5,1⟩,⟨1,9,1,-7⟩] = true := by decide +kernel
theorem test361W4 : four 1 1 (-3) 1 5 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool361W4]
  exact run361W4

theorem test361W5 : four 1 1 (-3) 1 5 9 = true := by decide +kernel
theorem test361W6 : four 1 1 (-3) 1 5 13 = true := by decide +kernel
theorem checked361 : line 1 1 (-3) 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test361W0,test361W1,test361W2,test361W3,test361W4,test361W5,test361W6]

end Pivot.Scalar
