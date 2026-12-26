import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test344W0 : four 1 1 (-7) 1 (-7) (-11) = true := by decide +kernel
theorem test344W1 : four 1 1 (-7) 1 (-7) (-7) = true := by decide +kernel
theorem test344W2 : four 1 1 (-7) 1 (-7) (-3) = true := by decide +kernel
theorem test344W3 : four 1 1 (-7) 1 (-7) 1 = true := by decide +kernel
theorem test344W4 : four 1 1 (-7) 1 (-7) 5 = true := by decide +kernel
private theorem pool344W5 :
    pool ⟨1,1,1,1,1,1,-7,1,-7,9⟩ false = [⟨1,-3,1,5⟩,⟨1,-3,5,1⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩] := by decide +kernel
private theorem run344W5 :
    run 1024 5 ⟨52,148,180,180,36,52,-252,52,-252,340⟩ [⟨1,1,1,1⟩,⟨1,1,-7,-7⟩,⟨1,-7,1,9⟩,⟨1,-7,9,1⟩] [⟨1,-3,1,5⟩,⟨1,-3,5,1⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩] = true := by decide +kernel
theorem test344W5 : four 1 1 (-7) 1 (-7) 9 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool344W5]
  exact run344W5

theorem test344W6 : four 1 1 (-7) 1 (-7) 13 = true := by decide +kernel
theorem checked344 : line 1 1 (-7) 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test344W0,test344W1,test344W2,test344W3,test344W4,test344W5,test344W6]
theorem test334W0 : four 1 1 (-11) 1 9 (-11) = true := by decide +kernel
theorem test334W1 : four 1 1 (-11) 1 9 (-7) = true := by decide +kernel
theorem test334W2 : four 1 1 (-11) 1 9 (-3) = true := by decide +kernel
theorem test334W3 : four 1 1 (-11) 1 9 1 = true := by decide +kernel
theorem test334W4 : four 1 1 (-11) 1 9 5 = true := by decide +kernel
theorem test334W5 : four 1 1 (-11) 1 9 9 = true := by decide +kernel
theorem test334W6 : four 1 1 (-11) 1 9 13 = true := by decide +kernel
theorem checked334 : line 1 1 (-11) 1 9 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test334W0,test334W1,test334W2,test334W3,test334W4,test334W5,test334W6]
theorem checked040 : line (-3) (-3) (-11) 1 9 = true := by decide +kernel
theorem checked054 : line (-3) (-3) (-7) 1 9 = true := by decide +kernel
theorem checked076 : line (-3) (-3) 1 (-3) 13 = true := by decide +kernel
theorem checked116 : line (-3) (-3) 13 (-3) 5 = true := by decide +kernel
theorem checked170 : line (-3) 1 1 (-3) (-3) = true := by decide +kernel
theorem checked223 : line (-3) 1 13 1 13 = true := by decide +kernel
theorem checked282 : line 1 (-3) 5 (-3) (-3) = true := by decide +kernel
theorem checked328 : line 1 1 (-11) (-3) 13 = true := by decide +kernel
theorem checked419 : line 1 1 13 1 13 = true := by decide +kernel

end Pivot.Scalar
