import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test390W0 : four 1 1 5 1 9 (-11) = true := by decide +kernel
theorem test390W1 : four 1 1 5 1 9 (-7) = true := by decide +kernel
theorem test390W2 : four 1 1 5 1 9 (-3) = true := by decide +kernel
theorem test390W3 : four 1 1 5 1 9 1 = true := by decide +kernel
private theorem pool390W4 :
    pool ⟨1,1,1,1,1,1,5,1,9,5⟩ false = [⟨1,-7,-3,1⟩,⟨1,-7,1,-7⟩,⟨1,-3,-7,-3⟩,⟨1,-3,1,-3⟩,⟨1,1,-3,-7⟩,⟨1,1,1,1⟩,⟨1,1,5,9⟩,⟨1,5,1,5⟩,⟨1,5,9,5⟩,⟨1,9,1,9⟩,⟨1,9,5,1⟩] := by decide +kernel
private theorem run390W4 :
    run 256 5 ⟨52,156,100,156,64,60,216,64,316,216⟩ [⟨1,1,1,1⟩,⟨1,1,5,9⟩,⟨1,5,1,5⟩,⟨1,9,5,1⟩] [⟨1,-7,-3,1⟩,⟨1,-7,1,-7⟩,⟨1,-3,-7,-3⟩,⟨1,-3,1,-3⟩,⟨1,1,-3,-7⟩,⟨1,1,1,1⟩,⟨1,1,5,9⟩,⟨1,5,1,5⟩,⟨1,5,9,5⟩,⟨1,9,1,9⟩,⟨1,9,5,1⟩] = true := by decide +kernel
theorem test390W4 : four 1 1 5 1 9 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool390W4]
  exact run390W4

theorem test390W5 : four 1 1 5 1 9 9 = true := by decide +kernel
theorem test390W6 : four 1 1 5 1 9 13 = true := by decide +kernel
theorem checked390 : line 1 1 5 1 9 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test390W0,test390W1,test390W2,test390W3,test390W4,test390W5,test390W6]
theorem test343W0 : four 1 1 (-7) 1 (-11) (-11) = true := by decide +kernel
theorem test343W1 : four 1 1 (-7) 1 (-11) (-7) = true := by decide +kernel
theorem test343W2 : four 1 1 (-7) 1 (-11) (-3) = true := by decide +kernel
theorem test343W3 : four 1 1 (-7) 1 (-11) 1 = true := by decide +kernel
theorem test343W4 : four 1 1 (-7) 1 (-11) 5 = true := by decide +kernel
theorem test343W5 : four 1 1 (-7) 1 (-11) 9 = true := by decide +kernel
theorem test343W6 : four 1 1 (-7) 1 (-11) 13 = true := by decide +kernel
theorem checked343 : line 1 1 (-7) 1 (-11) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test343W0,test343W1,test343W2,test343W3,test343W4,test343W5,test343W6]
theorem checked063 : line (-3) (-3) (-3) 1 (-11) = true := by decide +kernel
theorem checked095 : line (-3) (-3) 5 1 5 = true := by decide +kernel
theorem checked132 : line (-3) 1 (-11) (-3) 13 = true := by decide +kernel
theorem checked198 : line (-3) 1 9 (-3) (-3) = true := by decide +kernel
theorem checked242 : line 1 (-3) (-7) (-3) 5 = true := by decide +kernel
theorem checked303 : line 1 (-3) 9 1 (-3) = true := by decide +kernel
theorem checked371 : line 1 1 1 1 (-11) = true := by decide +kernel

end Pivot.Scalar
