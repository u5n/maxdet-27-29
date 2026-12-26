import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test353W0 : four 1 1 (-3) (-3) 1 (-11) = true := by decide +kernel
theorem test353W1 : four 1 1 (-3) (-3) 1 (-7) = true := by decide +kernel
private theorem pool353W2 :
    pool ⟨1,1,1,1,1,1,-3,-3,1,-3⟩ false = [⟨-3,1,1,5⟩,⟨1,-7,1,-3⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,1⟩,⟨1,1,-7,5⟩,⟨1,1,-3,1⟩,⟨1,1,1,-3⟩,⟨1,1,5,-7⟩,⟨1,5,-3,-7⟩,⟨1,5,1,-3⟩,⟨1,9,1,-3⟩] := by decide +kernel
private theorem run353W2 :
    run 128 5 ⟨60,60,68,228,44,56,-72,-152,-24,-156⟩ [⟨1,1,1,-3⟩,⟨1,1,-3,1⟩,⟨1,-3,1,-3⟩,⟨-3,1,-3,1⟩] [⟨-3,1,1,5⟩,⟨1,-7,1,-3⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,1⟩,⟨1,1,-7,5⟩,⟨1,1,-3,1⟩,⟨1,1,1,-3⟩,⟨1,1,5,-7⟩,⟨1,5,-3,-7⟩,⟨1,5,1,-3⟩,⟨1,9,1,-3⟩] = true := by decide +kernel
theorem test353W2 : four 1 1 (-3) (-3) 1 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool353W2]
  exact run353W2

theorem test353W3 : four 1 1 (-3) (-3) 1 1 = true := by decide +kernel
theorem test353W4 : four 1 1 (-3) (-3) 1 5 = true := by decide +kernel
theorem test353W5 : four 1 1 (-3) (-3) 1 9 = true := by decide +kernel
theorem test353W6 : four 1 1 (-3) (-3) 1 13 = true := by decide +kernel
theorem checked353 : line 1 1 (-3) (-3) 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test353W0,test353W1,test353W2,test353W3,test353W4,test353W5,test353W6]
theorem checked135 : line (-3) 1 (-11) 1 (-3) = true := by decide +kernel
theorem checked153 : line (-3) 1 (-7) 1 13 = true := by decide +kernel
theorem checked213 : line (-3) 1 13 (-3) 1 = true := by decide +kernel
theorem checked266 : line 1 (-3) 1 (-3) (-11) = true := by decide +kernel
theorem checked318 : line 1 (-3) 13 1 1 = true := by decide +kernel
theorem checked406 : line 1 1 13 (-3) (-11) = true := by decide +kernel

end Pivot.Scalar
