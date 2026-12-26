import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test403W0 : four 1 1 9 1 5 (-11) = true := by decide +kernel
theorem test403W1 : four 1 1 9 1 5 (-7) = true := by decide +kernel
theorem test403W2 : four 1 1 9 1 5 (-3) = true := by decide +kernel
theorem test403W3 : four 1 1 9 1 5 1 = true := by decide +kernel
private theorem pool403W4 :
    pool ⟨1,1,1,1,1,1,9,1,5,5⟩ false = [⟨1,-7,-7,1⟩,⟨1,-7,1,-3⟩,⟨1,-3,-3,-7⟩,⟨1,-3,-3,1⟩,⟨1,1,-7,-3⟩,⟨1,1,1,1⟩,⟨1,1,9,5⟩,⟨1,5,5,1⟩,⟨1,5,5,9⟩,⟨1,9,1,5⟩,⟨1,9,9,1⟩] := by decide +kernel
private theorem run403W4 :
    run 256 5 ⟨52,156,156,100,64,64,316,60,216,216⟩ [⟨1,1,1,1⟩,⟨1,1,9,5⟩,⟨1,9,1,5⟩,⟨1,5,5,1⟩] [⟨1,-7,-7,1⟩,⟨1,-7,1,-3⟩,⟨1,-3,-3,-7⟩,⟨1,-3,-3,1⟩,⟨1,1,-7,-3⟩,⟨1,1,1,1⟩,⟨1,1,9,5⟩,⟨1,5,5,1⟩,⟨1,5,5,9⟩,⟨1,9,1,5⟩,⟨1,9,9,1⟩] = true := by decide +kernel
theorem test403W4 : four 1 1 9 1 5 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool403W4]
  exact run403W4

theorem test403W5 : four 1 1 9 1 5 9 = true := by decide +kernel
theorem test403W6 : four 1 1 9 1 5 13 = true := by decide +kernel
theorem checked403 : line 1 1 9 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test403W0,test403W1,test403W2,test403W3,test403W4,test403W5,test403W6]
theorem test399W0 : four 1 1 9 1 (-11) (-11) = true := by decide +kernel
theorem test399W1 : four 1 1 9 1 (-11) (-7) = true := by decide +kernel
theorem test399W2 : four 1 1 9 1 (-11) (-3) = true := by decide +kernel
theorem test399W3 : four 1 1 9 1 (-11) 1 = true := by decide +kernel
theorem test399W4 : four 1 1 9 1 (-11) 5 = true := by decide +kernel
theorem test399W5 : four 1 1 9 1 (-11) 9 = true := by decide +kernel
theorem test399W6 : four 1 1 9 1 (-11) 13 = true := by decide +kernel
theorem checked399 : line 1 1 9 1 (-11) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test399W0,test399W1,test399W2,test399W3,test399W4,test399W5,test399W6]
theorem checked064 : line (-3) (-3) (-3) 1 (-7) = true := by decide +kernel
theorem checked096 : line (-3) (-3) 5 1 9 = true := by decide +kernel
theorem checked133 : line (-3) 1 (-11) 1 (-11) = true := by decide +kernel
theorem checked199 : line (-3) 1 9 (-3) 1 = true := by decide +kernel
theorem checked243 : line 1 (-3) (-7) (-3) 9 = true := by decide +kernel
theorem checked304 : line 1 (-3) 9 1 1 = true := by decide +kernel
theorem checked372 : line 1 1 1 1 (-7) = true := by decide +kernel

end Pivot.Scalar
