import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test379W0 : four 1 1 5 (-3) (-7) (-11) = true := by decide +kernel
theorem test379W1 : four 1 1 5 (-3) (-7) (-7) = true := by decide +kernel
private theorem pool379W2 :
    pool ⟨1,1,1,1,1,1,5,-3,-7,-3⟩ false = [⟨1,-7,1,-3⟩,⟨1,-3,-3,-7⟩,⟨1,-3,1,-3⟩,⟨1,1,-3,1⟩,⟨1,1,1,-3⟩,⟨1,1,5,-7⟩,⟨1,5,1,-3⟩,⟨1,5,5,1⟩,⟨1,9,1,-3⟩] := by decide +kernel
private theorem run379W2 :
    run 128 5 ⟨60,124,84,276,76,64,192,-160,-288,-188⟩ [⟨1,1,1,-3⟩,⟨1,1,5,-7⟩,⟨1,5,1,-3⟩,⟨-3,-7,-3,1⟩] [⟨1,-7,1,-3⟩,⟨1,-3,-3,-7⟩,⟨1,-3,1,-3⟩,⟨1,1,-3,1⟩,⟨1,1,1,-3⟩,⟨1,1,5,-7⟩,⟨1,5,1,-3⟩,⟨1,5,5,1⟩,⟨1,9,1,-3⟩] = true := by decide +kernel
theorem test379W2 : four 1 1 5 (-3) (-7) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool379W2]
  exact run379W2

theorem test379W3 : four 1 1 5 (-3) (-7) 1 = true := by decide +kernel
theorem test379W4 : four 1 1 5 (-3) (-7) 5 = true := by decide +kernel
theorem test379W5 : four 1 1 5 (-3) (-7) 9 = true := by decide +kernel
theorem test379W6 : four 1 1 5 (-3) (-7) 13 = true := by decide +kernel
theorem checked379 : line 1 1 5 (-3) (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test379W0,test379W1,test379W2,test379W3,test379W4,test379W5,test379W6]
theorem test151W0 : four (-3) 1 (-7) 1 5 (-11) = true := by decide +kernel
theorem test151W1 : four (-3) 1 (-7) 1 5 (-7) = true := by decide +kernel
theorem test151W2 : four (-3) 1 (-7) 1 5 (-3) = true := by decide +kernel
theorem test151W3 : four (-3) 1 (-7) 1 5 1 = true := by decide +kernel
theorem test151W4 : four (-3) 1 (-7) 1 5 5 = true := by decide +kernel
theorem test151W5 : four (-3) 1 (-7) 1 5 9 = true := by decide +kernel
theorem test151W6 : four (-3) 1 (-7) 1 5 13 = true := by decide +kernel
theorem checked151 : line (-3) 1 (-7) 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test151W0,test151W1,test151W2,test151W3,test151W4,test151W5,test151W6]
theorem checked414 : line 1 1 13 1 (-7) = true := by decide +kernel
theorem checked088 : line (-3) (-3) 5 (-3) 5 = true := by decide +kernel
theorem checked126 : line (-3) 1 (-11) (-3) (-11) = true := by decide +kernel
theorem checked188 : line (-3) 1 5 (-3) 13 = true := by decide +kernel
theorem checked236 : line 1 (-3) (-11) 1 9 = true := by decide +kernel
theorem checked297 : line 1 (-3) 9 (-3) 1 = true := by decide +kernel
theorem checked365 : line 1 1 1 (-3) (-7) = true := by decide +kernel
theorem checked024 : three 1 1 1 = true := by decide +kernel

end Pivot.Scalar
