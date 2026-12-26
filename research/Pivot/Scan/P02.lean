import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test387W0 : four 1 1 5 1 (-3) (-11) = true := by decide +kernel
private theorem pool387W1 :
    pool ⟨1,1,1,1,1,1,5,1,-3,-7⟩ false = [⟨-3,1,1,1⟩,⟨1,-7,-3,5⟩,⟨1,-3,-7,1⟩,⟨1,-3,1,9⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,1,-7⟩,⟨1,5,9,1⟩,⟨1,9,5,-3⟩] := by decide +kernel
private theorem run387W1 :
    run 256 5 ⟨52,84,124,108,52,48,192,40,-104,-204⟩ [⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,5,1,-7⟩,⟨1,-3,-7,1⟩] [⟨-3,1,1,1⟩,⟨1,-7,-3,5⟩,⟨1,-3,-7,1⟩,⟨1,-3,1,9⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,1,-7⟩,⟨1,5,9,1⟩,⟨1,9,5,-3⟩] = true := by decide +kernel
theorem test387W1 : four 1 1 5 1 (-3) (-7) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool387W1]
  exact run387W1

private theorem pool387W2 :
    pool ⟨1,1,1,1,1,1,5,1,-3,-3⟩ false = [⟨-3,-7,-3,-7⟩,⟨-3,-7,1,-3⟩,⟨-3,-3,-7,-7⟩,⟨-3,-3,-3,5⟩,⟨-3,-3,1,1⟩,⟨-3,-3,5,-3⟩,⟨-3,1,-7,-3⟩,⟨-3,1,-3,1⟩,⟨-3,5,-3,-3⟩,⟨1,-7,-7,1⟩,⟨1,-7,1,9⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,5⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,1,-3⟩,⟨1,5,5,1⟩,⟨1,9,1,-7⟩,⟨1,9,9,1⟩] := by decide +kernel
private theorem run387W2 :
    run 128 5 ⟨52,84,84,68,52,52,180,44,-84,-84⟩ [⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,5,1,-3⟩,⟨1,-3,-3,1⟩] [⟨-3,-7,-3,-7⟩,⟨-3,-7,1,-3⟩,⟨-3,-3,-7,-7⟩,⟨-3,-3,-3,5⟩,⟨-3,-3,1,1⟩,⟨-3,-3,5,-3⟩,⟨-3,1,-7,-3⟩,⟨-3,1,-3,1⟩,⟨-3,5,-3,-3⟩,⟨1,-7,-7,1⟩,⟨1,-7,1,9⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,5⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,1,-3⟩,⟨1,5,5,1⟩,⟨1,9,1,-7⟩,⟨1,9,9,1⟩] = true := by decide +kernel
theorem test387W2 : four 1 1 5 1 (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool387W2]
  exact run387W2

theorem test387W3 : four 1 1 5 1 (-3) 1 = true := by decide +kernel
private theorem pool387W4 :
    pool ⟨1,1,1,1,1,1,5,1,-3,5⟩ false = [⟨1,-7,1,-7⟩,⟨1,-7,9,1⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,1⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,-3,1⟩,⟨1,5,1,5⟩,⟨1,9,-7,1⟩] := by decide +kernel
private theorem run387W4 :
    run (-128) 5 ⟨52,84,100,84,52,60,156,52,-44,156⟩ [⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,5,1,5⟩,⟨1,-3,5,1⟩] [⟨1,-7,1,-7⟩,⟨1,-7,9,1⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,1⟩,⟨1,1,-7,9⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,1,9,-7⟩,⟨1,5,-3,1⟩,⟨1,5,1,5⟩,⟨1,9,-7,1⟩] = true := by decide +kernel
theorem test387W4 : four 1 1 5 1 (-3) 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool387W4]
  exact run387W4

theorem test387W5 : four 1 1 5 1 (-3) 9 = true := by decide +kernel
theorem test387W6 : four 1 1 5 1 (-3) 13 = true := by decide +kernel
theorem checked387 : line 1 1 5 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test387W0,test387W1,test387W2,test387W3,test387W4,test387W5,test387W6]

end Pivot.Scalar
