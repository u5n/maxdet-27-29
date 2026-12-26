import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test249W0 : four 1 (-3) (-7) 1 5 (-11) = true := by decide +kernel
theorem test249W1 : four 1 (-3) (-7) 1 5 (-7) = true := by decide +kernel
private theorem pool249W2 :
    pool ⟨1,1,1,1,1,-3,-7,1,5,-3⟩ false = [⟨1,-7,-3,1⟩,⟨1,-3,-7,-3⟩,⟨1,-3,-3,1⟩,⟨1,1,-7,5⟩,⟨1,1,-3,1⟩,⟨1,1,1,-3⟩,⟨1,5,-3,1⟩,⟨1,5,1,5⟩,⟨1,9,-3,1⟩] := by decide +kernel
private theorem run249W2 :
    run 128 5 ⟨60,124,276,84,76,-160,-288,64,192,-188⟩ [⟨1,1,-3,1⟩,⟨1,1,-7,5⟩,⟨-3,-7,1,-3⟩,⟨1,5,-3,1⟩] [⟨1,-7,-3,1⟩,⟨1,-3,-7,-3⟩,⟨1,-3,-3,1⟩,⟨1,1,-7,5⟩,⟨1,1,-3,1⟩,⟨1,1,1,-3⟩,⟨1,5,-3,1⟩,⟨1,5,1,5⟩,⟨1,9,-3,1⟩] = true := by decide +kernel
theorem test249W2 : four 1 (-3) (-7) 1 5 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool249W2]
  exact run249W2

theorem test249W3 : four 1 (-3) (-7) 1 5 1 = true := by decide +kernel
theorem test249W4 : four 1 (-3) (-7) 1 5 5 = true := by decide +kernel
theorem test249W5 : four 1 (-3) (-7) 1 5 9 = true := by decide +kernel
theorem test249W6 : four 1 (-3) (-7) 1 5 13 = true := by decide +kernel
theorem checked249 : line 1 (-3) (-7) 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test249W0,test249W1,test249W2,test249W3,test249W4,test249W5,test249W6]
theorem test415W0 : four 1 1 13 1 (-3) (-11) = true := by decide +kernel
theorem test415W1 : four 1 1 13 1 (-3) (-7) = true := by decide +kernel
theorem test415W2 : four 1 1 13 1 (-3) (-3) = true := by decide +kernel
theorem test415W3 : four 1 1 13 1 (-3) 1 = true := by decide +kernel
theorem test415W4 : four 1 1 13 1 (-3) 5 = true := by decide +kernel
theorem test415W5 : four 1 1 13 1 (-3) 9 = true := by decide +kernel
theorem test415W6 : four 1 1 13 1 (-3) 13 = true := by decide +kernel
theorem checked415 : line 1 1 13 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test415W0,test415W1,test415W2,test415W3,test415W4,test415W5,test415W6]
theorem checked157 : line (-3) 1 (-3) (-3) 1 = true := by decide +kernel
theorem checked075 : line (-3) (-3) 1 (-3) 9 = true := by decide +kernel
theorem checked114 : line (-3) (-3) 13 (-3) (-3) = true := by decide +kernel
theorem checked168 : line (-3) 1 1 (-3) (-11) = true := by decide +kernel
theorem checked221 : line (-3) 1 13 1 5 = true := by decide +kernel
theorem checked280 : line 1 (-3) 5 (-3) (-11) = true := by decide +kernel
theorem checked326 : line 1 1 (-11) (-3) 5 = true := by decide +kernel
theorem checked416 : line 1 1 13 1 1 = true := by decide +kernel

end Pivot.Scalar
