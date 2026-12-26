import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test162W0 : four (-3) 1 (-3) 1 (-7) (-11) = true := by decide +kernel
theorem test162W1 : four (-3) 1 (-3) 1 (-7) (-7) = true := by decide +kernel
private theorem pool162W2 :
    pool ⟨1,1,1,1,-3,1,-3,1,-7,-3⟩ false = [⟨1,-7,-3,1⟩,⟨1,-7,5,-3⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,1,-3,5⟩,⟨1,1,5,1⟩] := by decide +kernel
private theorem run162W2 :
    run 128 5 ⟨60,276,68,108,-160,56,-132,68,-264,-48⟩ [⟨1,-3,1,1⟩,⟨-3,1,-3,-7⟩,⟨1,-3,1,-3⟩,⟨1,-7,-3,1⟩] [⟨1,-7,-3,1⟩,⟨1,-7,5,-3⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,1,-3,5⟩,⟨1,1,5,1⟩] = true := by decide +kernel
theorem test162W2 : four (-3) 1 (-3) 1 (-7) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool162W2]
  exact run162W2

theorem test162W3 : four (-3) 1 (-3) 1 (-7) 1 = true := by decide +kernel
private theorem pool162W4 :
    pool ⟨1,1,1,1,-3,1,-3,1,-7,5⟩ false = [⟨1,-7,-3,-3⟩,⟨1,-7,5,1⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,1,-3,1⟩,⟨1,1,5,5⟩] := by decide +kernel
private theorem run162W4 :
    run 128 5 ⟨60,276,84,124,-160,64,-188,76,-288,192⟩ [⟨1,-3,1,1⟩,⟨-3,1,-3,-7⟩,⟨1,-3,1,5⟩,⟨1,-7,5,1⟩] [⟨1,-7,-3,-3⟩,⟨1,-7,5,1⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,1,-3,1⟩,⟨1,1,5,5⟩] = true := by decide +kernel
theorem test162W4 : four (-3) 1 (-3) 1 (-7) 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool162W4]
  exact run162W4

theorem test162W5 : four (-3) 1 (-3) 1 (-7) 9 = true := by decide +kernel
theorem test162W6 : four (-3) 1 (-3) 1 (-7) 13 = true := by decide +kernel
theorem checked162 : line (-3) 1 (-3) 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test162W0,test162W1,test162W2,test162W3,test162W4,test162W5,test162W6]
theorem test193W0 : four (-3) 1 5 1 5 (-11) = true := by decide +kernel
theorem test193W1 : four (-3) 1 5 1 5 (-7) = true := by decide +kernel
theorem test193W2 : four (-3) 1 5 1 5 (-3) = true := by decide +kernel
theorem test193W3 : four (-3) 1 5 1 5 1 = true := by decide +kernel
theorem test193W4 : four (-3) 1 5 1 5 5 = true := by decide +kernel
theorem test193W5 : four (-3) 1 5 1 5 9 = true := by decide +kernel
theorem test193W6 : four (-3) 1 5 1 5 13 = true := by decide +kernel
theorem checked193 : line (-3) 1 5 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test193W0,test193W1,test193W2,test193W3,test193W4,test193W5,test193W6]
theorem checked036 : line (-3) (-3) (-11) 1 (-7) = true := by decide +kernel
theorem checked046 : line (-3) (-3) (-7) (-3) 5 = true := by decide +kernel
theorem checked065 : line (-3) (-3) (-3) 1 (-3) = true := by decide +kernel
theorem checked098 : line (-3) (-3) 9 (-3) (-11) = true := by decide +kernel
theorem checked138 : line (-3) 1 (-11) 1 9 = true := by decide +kernel
theorem checked202 : line (-3) 1 9 (-3) 13 = true := by decide +kernel
theorem checked248 : line 1 (-3) (-7) 1 1 = true := by decide +kernel
theorem checked307 : line 1 (-3) 9 1 13 = true := by decide +kernel
theorem checked375 : line 1 1 1 1 5 = true := by decide +kernel

end Pivot.Scalar
