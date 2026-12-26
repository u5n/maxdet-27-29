import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test277W0 : four 1 (-3) 1 1 5 (-11) = true := by decide +kernel
theorem test277W1 : four 1 (-3) 1 1 5 (-7) = true := by decide +kernel
private theorem pool277W2 :
    pool ⟨1,1,1,1,1,-3,1,1,5,-3⟩ false = [⟨1,-7,-3,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,1⟩,⟨1,1,1,5⟩,⟨1,5,-7,5⟩,⟨1,5,-3,1⟩,⟨1,9,-3,1⟩] := by decide +kernel
private theorem run277W2 :
    run 128 5 ⟨60,76,228,84,52,-152,-48,64,168,-148⟩ [⟨1,1,-3,1⟩,⟨1,1,1,5⟩,⟨-3,1,1,-3⟩,⟨1,5,-3,1⟩] [⟨1,-7,-3,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,1⟩,⟨1,1,1,5⟩,⟨1,5,-7,5⟩,⟨1,5,-3,1⟩,⟨1,9,-3,1⟩] = true := by decide +kernel
theorem test277W2 : four 1 (-3) 1 1 5 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool277W2]
  exact run277W2

theorem test277W3 : four 1 (-3) 1 1 5 1 = true := by decide +kernel
theorem test277W4 : four 1 (-3) 1 1 5 5 = true := by decide +kernel
theorem test277W5 : four 1 (-3) 1 1 5 9 = true := by decide +kernel
theorem test277W6 : four 1 (-3) 1 1 5 13 = true := by decide +kernel
theorem checked277 : line 1 (-3) 1 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test277W0,test277W1,test277W2,test277W3,test277W4,test277W5,test277W6]
theorem test391W0 : four 1 1 5 1 13 (-11) = true := by decide +kernel
theorem test391W1 : four 1 1 5 1 13 (-7) = true := by decide +kernel
theorem test391W2 : four 1 1 5 1 13 (-3) = true := by decide +kernel
theorem test391W3 : four 1 1 5 1 13 1 = true := by decide +kernel
theorem test391W4 : four 1 1 5 1 13 5 = true := by decide +kernel
theorem test391W5 : four 1 1 5 1 13 9 = true := by decide +kernel
theorem test391W6 : four 1 1 5 1 13 13 = true := by decide +kernel
theorem checked391 : line 1 1 5 1 13 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test391W0,test391W1,test391W2,test391W3,test391W4,test391W5,test391W6]
theorem checked029 : line (-3) (-3) (-11) (-3) (-7) = true := by decide +kernel
theorem checked038 : line (-3) (-3) (-11) 1 1 = true := by decide +kernel
theorem checked048 : line (-3) (-3) (-7) (-3) 13 = true := by decide +kernel
theorem checked068 : line (-3) (-3) (-3) 1 9 = true := by decide +kernel
theorem checked102 : line (-3) (-3) 9 (-3) 5 = true := by decide +kernel
theorem checked142 : line (-3) 1 (-7) (-3) (-3) = true := by decide +kernel
theorem checked206 : line (-3) 1 9 1 1 = true := by decide +kernel
theorem checked254 : line 1 (-3) (-3) (-3) (-3) = true := by decide +kernel
theorem checked311 : line 1 (-3) 13 (-3) 1 = true := by decide +kernel
theorem checked384 : line 1 1 5 (-3) 13 = true := by decide +kernel

end Pivot.Scalar
