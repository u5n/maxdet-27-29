import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test347W0 : four 1 1 (-7) 1 5 (-11) = true := by decide +kernel
theorem test347W1 : four 1 1 (-7) 1 5 (-7) = true := by decide +kernel
private theorem pool347W2 :
    pool ⟨1,1,1,1,1,1,-7,1,5,-3⟩ false = [⟨-3,1,1,1⟩,⟨1,-7,1,-3⟩,⟨1,-7,9,1⟩,⟨1,-3,5,-7⟩,⟨1,-3,5,1⟩,⟨1,1,-7,5⟩,⟨1,1,1,1⟩,⟨1,1,9,-3⟩,⟨1,5,-3,1⟩,⟨1,5,-3,9⟩,⟨1,9,-7,1⟩,⟨1,9,1,5⟩] := by decide +kernel
private theorem run347W2 :
    run 256 5 ⟨52,124,108,84,48,40,-204,52,192,-104⟩ [⟨1,1,1,1⟩,⟨1,1,-7,5⟩,⟨1,-7,1,-3⟩,⟨1,5,-3,1⟩] [⟨-3,1,1,1⟩,⟨1,-7,1,-3⟩,⟨1,-7,9,1⟩,⟨1,-3,5,-7⟩,⟨1,-3,5,1⟩,⟨1,1,-7,5⟩,⟨1,1,1,1⟩,⟨1,1,9,-3⟩,⟨1,5,-3,1⟩,⟨1,5,-3,9⟩,⟨1,9,-7,1⟩,⟨1,9,1,5⟩] = true := by decide +kernel
theorem test347W2 : four 1 1 (-7) 1 5 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool347W2]
  exact run347W2

theorem test347W3 : four 1 1 (-7) 1 5 1 = true := by decide +kernel
theorem test347W4 : four 1 1 (-7) 1 5 5 = true := by decide +kernel
theorem test347W5 : four 1 1 (-7) 1 5 9 = true := by decide +kernel
theorem test347W6 : four 1 1 (-7) 1 5 13 = true := by decide +kernel
theorem checked347 : line 1 1 (-7) 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test347W0,test347W1,test347W2,test347W3,test347W4,test347W5,test347W6]
theorem checked115 : line (-3) (-3) 13 (-3) 1 = true := by decide +kernel
theorem checked169 : line (-3) 1 1 (-3) (-7) = true := by decide +kernel
theorem checked222 : line (-3) 1 13 1 9 = true := by decide +kernel
theorem checked281 : line 1 (-3) 5 (-3) (-7) = true := by decide +kernel
theorem checked327 : line 1 1 (-11) (-3) 9 = true := by decide +kernel
theorem checked418 : line 1 1 13 1 9 = true := by decide +kernel

end Pivot.Scalar
