import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test386W0 : four 1 1 5 1 (-7) (-11) = true := by decide +kernel
theorem test386W1 : four 1 1 5 1 (-7) (-7) = true := by decide +kernel
private theorem pool386W2 :
    pool ⟨1,1,1,1,1,1,5,1,-7,-3⟩ false = [⟨-3,1,1,1⟩,⟨1,-7,-3,1⟩,⟨1,-7,1,9⟩,⟨1,-3,-7,5⟩,⟨1,-3,1,5⟩,⟨1,1,-3,9⟩,⟨1,1,1,1⟩,⟨1,1,5,-7⟩,⟨1,5,1,-3⟩,⟨1,5,9,-3⟩,⟨1,9,1,-7⟩,⟨1,9,5,1⟩] := by decide +kernel
private theorem run386W2 :
    run 256 5 ⟨52,124,84,108,48,52,192,40,-204,-104⟩ [⟨1,1,1,1⟩,⟨1,1,5,-7⟩,⟨1,5,1,-3⟩,⟨1,-7,-3,1⟩] [⟨-3,1,1,1⟩,⟨1,-7,-3,1⟩,⟨1,-7,1,9⟩,⟨1,-3,-7,5⟩,⟨1,-3,1,5⟩,⟨1,1,-3,9⟩,⟨1,1,1,1⟩,⟨1,1,5,-7⟩,⟨1,5,1,-3⟩,⟨1,5,9,-3⟩,⟨1,9,1,-7⟩,⟨1,9,5,1⟩] = true := by decide +kernel
theorem test386W2 : four 1 1 5 1 (-7) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool386W2]
  exact run386W2

theorem test386W3 : four 1 1 5 1 (-7) 1 = true := by decide +kernel
theorem test386W4 : four 1 1 5 1 (-7) 5 = true := by decide +kernel
theorem test386W5 : four 1 1 5 1 (-7) 9 = true := by decide +kernel
theorem test386W6 : four 1 1 5 1 (-7) 13 = true := by decide +kernel
theorem checked386 : line 1 1 5 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test386W0,test386W1,test386W2,test386W3,test386W4,test386W5,test386W6]
theorem checked108 : line (-3) (-3) 9 1 1 = true := by decide +kernel
theorem checked155 : line (-3) 1 (-3) (-3) (-7) = true := by decide +kernel
theorem checked215 : line (-3) 1 13 (-3) 9 = true := by decide +kernel
theorem checked270 : line 1 (-3) 1 (-3) 5 = true := by decide +kernel
theorem checked320 : line 1 (-3) 13 1 9 = true := by decide +kernel
theorem checked408 : line 1 1 13 (-3) (-3) = true := by decide +kernel

end Pivot.Scalar
