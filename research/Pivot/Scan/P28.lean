import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test348W0 : four 1 1 (-7) 1 9 (-11) = true := by decide +kernel
private theorem pool348W1 :
    pool ⟨1,1,1,1,1,1,-7,1,9,-7⟩ false = [⟨1,-3,1,-3⟩,⟨1,-3,5,1⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,5,-3,1⟩,⟨1,5,1,5⟩] := by decide +kernel
private theorem run348W1 :
    run 1024 5 ⟨52,180,148,180,52,36,-252,52,340,-252⟩ [⟨1,1,1,1⟩,⟨1,1,-7,9⟩,⟨1,-7,1,-7⟩,⟨1,9,-7,1⟩] [⟨1,-3,1,-3⟩,⟨1,-3,5,1⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,5,-3,1⟩,⟨1,5,1,5⟩] = true := by decide +kernel
theorem test348W1 : four 1 1 (-7) 1 9 (-7) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool348W1]
  exact run348W1

theorem test348W2 : four 1 1 (-7) 1 9 (-3) = true := by decide +kernel
theorem test348W3 : four 1 1 (-7) 1 9 1 = true := by decide +kernel
theorem test348W4 : four 1 1 (-7) 1 9 5 = true := by decide +kernel
theorem test348W5 : four 1 1 (-7) 1 9 9 = true := by decide +kernel
theorem test348W6 : four 1 1 (-7) 1 9 13 = true := by decide +kernel
theorem checked348 : line 1 1 (-7) 1 9 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test348W0,test348W1,test348W2,test348W3,test348W4,test348W5,test348W6]
theorem test268W0 : four 1 (-3) 1 (-3) (-3) (-11) = true := by decide +kernel
theorem test268W1 : four 1 (-3) 1 (-3) (-3) (-7) = true := by decide +kernel
theorem test268W2 : four 1 (-3) 1 (-3) (-3) (-3) = true := by decide +kernel
theorem test268W3 : four 1 (-3) 1 (-3) (-3) 1 = true := by decide +kernel
theorem test268W4 : four 1 (-3) 1 (-3) (-3) 5 = true := by decide +kernel
theorem test268W5 : four 1 (-3) 1 (-3) (-3) 9 = true := by decide +kernel
theorem test268W6 : four 1 (-3) 1 (-3) (-3) 13 = true := by decide +kernel
theorem checked268 : line 1 (-3) 1 (-3) (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test268W0,test268W1,test268W2,test268W3,test268W4,test268W5,test268W6]
theorem checked033 : line (-3) (-3) (-11) (-3) 9 = true := by decide +kernel
theorem checked043 : line (-3) (-3) (-7) (-3) (-7) = true := by decide +kernel
theorem checked057 : line (-3) (-3) (-3) (-3) (-7) = true := by decide +kernel
theorem checked081 : line (-3) (-3) 1 1 5 = true := by decide +kernel
theorem checked119 : line (-3) (-3) 13 1 (-11) = true := by decide +kernel
theorem checked180 : line (-3) 1 1 1 9 = true := by decide +kernel
theorem checked226 : line 1 (-3) (-11) (-3) (-3) = true := by decide +kernel
theorem checked285 : line 1 (-3) 5 (-3) 9 = true := by decide +kernel
theorem checked335 : line 1 1 (-11) 1 13 = true := by decide +kernel
theorem checked004 : three (-3) (-3) 5 = true := by decide +kernel

end Pivot.Scalar
