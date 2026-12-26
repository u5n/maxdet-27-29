import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test275W0 : four 1 (-3) 1 1 (-3) (-11) = true := by decide +kernel
theorem test275W1 : four 1 (-3) 1 1 (-3) (-7) = true := by decide +kernel
private theorem pool275W2 :
    pool ⟨1,1,1,1,1,-3,1,1,-3,-3⟩ false = [⟨-3,1,5,1⟩,⟨1,-7,-3,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,5⟩,⟨1,1,-7,5⟩,⟨1,1,-3,1⟩,⟨1,1,1,-3⟩,⟨1,1,5,-7⟩,⟨1,5,-7,-3⟩,⟨1,5,-3,1⟩,⟨1,9,-3,1⟩] := by decide +kernel
private theorem run275W2 :
    run 128 5 ⟨60,60,228,68,44,-152,-24,56,-72,-156⟩ [⟨1,1,-3,1⟩,⟨1,1,1,-3⟩,⟨-3,1,1,-3⟩,⟨1,-3,-3,1⟩] [⟨-3,1,5,1⟩,⟨1,-7,-3,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,5⟩,⟨1,1,-7,5⟩,⟨1,1,-3,1⟩,⟨1,1,1,-3⟩,⟨1,1,5,-7⟩,⟨1,5,-7,-3⟩,⟨1,5,-3,1⟩,⟨1,9,-3,1⟩] = true := by decide +kernel
theorem test275W2 : four 1 (-3) 1 1 (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool275W2]
  exact run275W2

theorem test275W3 : four 1 (-3) 1 1 (-3) 1 = true := by decide +kernel
theorem test275W4 : four 1 (-3) 1 1 (-3) 5 = true := by decide +kernel
theorem test275W5 : four 1 (-3) 1 1 (-3) 9 = true := by decide +kernel
theorem test275W6 : four 1 (-3) 1 1 (-3) 13 = true := by decide +kernel
theorem checked275 : line 1 (-3) 1 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test275W0,test275W1,test275W2,test275W3,test275W4,test275W5,test275W6]
theorem checked158 : line (-3) 1 (-3) (-3) 5 = true := by decide +kernel
theorem checked050 : line (-3) (-3) (-7) 1 (-7) = true := by decide +kernel
theorem checked070 : line (-3) (-3) 1 (-3) (-11) = true := by decide +kernel
theorem checked109 : line (-3) (-3) 9 1 5 = true := by decide +kernel
theorem checked156 : line (-3) 1 (-3) (-3) (-3) = true := by decide +kernel
theorem checked216 : line (-3) 1 13 (-3) 13 = true := by decide +kernel
theorem checked271 : line 1 (-3) 1 (-3) 9 = true := by decide +kernel
theorem checked321 : line 1 (-3) 13 1 13 = true := by decide +kernel
theorem checked409 : line 1 1 13 (-3) 1 = true := by decide +kernel

end Pivot.Scalar
