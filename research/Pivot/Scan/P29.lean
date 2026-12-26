import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test381W0 : four 1 1 5 (-3) 1 (-11) = true := by decide +kernel
theorem test381W1 : four 1 1 5 (-3) 1 (-7) = true := by decide +kernel
private theorem pool381W2 :
    pool ⟨1,1,1,1,1,1,5,-3,1,-3⟩ false = [⟨1,-7,1,-3⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-3,-7⟩,⟨1,1,1,-3⟩,⟨1,1,5,1⟩,⟨1,5,1,-3⟩,⟨1,5,5,-7⟩,⟨1,9,1,-3⟩] := by decide +kernel
private theorem run381W2 :
    run 128 5 ⟨60,76,84,228,52,64,168,-152,-48,-148⟩ [⟨1,1,1,-3⟩,⟨1,1,5,1⟩,⟨1,5,1,-3⟩,⟨-3,1,-3,1⟩] [⟨1,-7,1,-3⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-3,-7⟩,⟨1,1,1,-3⟩,⟨1,1,5,1⟩,⟨1,5,1,-3⟩,⟨1,5,5,-7⟩,⟨1,9,1,-3⟩] = true := by decide +kernel
theorem test381W2 : four 1 1 5 (-3) 1 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool381W2]
  exact run381W2

theorem test381W3 : four 1 1 5 (-3) 1 1 = true := by decide +kernel
theorem test381W4 : four 1 1 5 (-3) 1 5 = true := by decide +kernel
theorem test381W5 : four 1 1 5 (-3) 1 9 = true := by decide +kernel
theorem test381W6 : four 1 1 5 (-3) 1 13 = true := by decide +kernel
theorem checked381 : line 1 1 5 (-3) 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test381W0,test381W1,test381W2,test381W3,test381W4,test381W5,test381W6]
theorem test255W0 : four 1 (-3) (-3) (-3) 1 (-11) = true := by decide +kernel
theorem test255W1 : four 1 (-3) (-3) (-3) 1 (-7) = true := by decide +kernel
theorem test255W2 : four 1 (-3) (-3) (-3) 1 (-3) = true := by decide +kernel
theorem test255W3 : four 1 (-3) (-3) (-3) 1 1 = true := by decide +kernel
theorem test255W4 : four 1 (-3) (-3) (-3) 1 5 = true := by decide +kernel
theorem test255W5 : four 1 (-3) (-3) (-3) 1 9 = true := by decide +kernel
theorem test255W6 : four 1 (-3) (-3) (-3) 1 13 = true := by decide +kernel
theorem checked255 : line 1 (-3) (-3) (-3) 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test255W0,test255W1,test255W2,test255W3,test255W4,test255W5,test255W6]
theorem checked030 : line (-3) (-3) (-11) (-3) (-3) = true := by decide +kernel
theorem checked039 : line (-3) (-3) (-11) 1 5 = true := by decide +kernel
theorem checked053 : line (-3) (-3) (-7) 1 5 = true := by decide +kernel
theorem checked074 : line (-3) (-3) 1 (-3) 5 = true := by decide +kernel
theorem checked113 : line (-3) (-3) 13 (-3) (-7) = true := by decide +kernel
theorem checked167 : line (-3) 1 (-3) 1 13 = true := by decide +kernel
theorem checked220 : line (-3) 1 13 1 1 = true := by decide +kernel
theorem checked279 : line 1 (-3) 1 1 13 = true := by decide +kernel
theorem checked325 : line 1 1 (-11) (-3) 1 = true := by decide +kernel
theorem checked413 : line 1 1 13 1 (-11) = true := by decide +kernel

end Pivot.Scalar
