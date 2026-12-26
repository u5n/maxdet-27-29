import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test358W0 : four 1 1 (-3) 1 (-7) (-11) = true := by decide +kernel
theorem test358W1 : four 1 1 (-3) 1 (-7) (-7) = true := by decide +kernel
theorem test358W2 : four 1 1 (-3) 1 (-7) (-3) = true := by decide +kernel
theorem test358W3 : four 1 1 (-3) 1 (-7) 1 = true := by decide +kernel
private theorem pool358W4 :
    pool ⟨1,1,1,1,1,1,-3,1,-7,5⟩ false = [⟨-3,1,1,1⟩,⟨1,-7,1,9⟩,⟨1,-7,5,1⟩,⟨1,-3,1,5⟩,⟨1,-3,9,5⟩,⟨1,1,-3,-7⟩,⟨1,1,1,1⟩,⟨1,1,5,9⟩,⟨1,5,-7,-3⟩,⟨1,5,1,-3⟩,⟨1,9,-3,1⟩,⟨1,9,1,-7⟩] := by decide +kernel
private theorem run358W4 :
    run 256 5 ⟨52,108,84,124,40,52,-104,48,-204,192⟩ [⟨1,1,1,1⟩,⟨1,1,-3,-7⟩,⟨1,-3,1,5⟩,⟨1,-7,5,1⟩] [⟨-3,1,1,1⟩,⟨1,-7,1,9⟩,⟨1,-7,5,1⟩,⟨1,-3,1,5⟩,⟨1,-3,9,5⟩,⟨1,1,-3,-7⟩,⟨1,1,1,1⟩,⟨1,1,5,9⟩,⟨1,5,-7,-3⟩,⟨1,5,1,-3⟩,⟨1,9,-3,1⟩,⟨1,9,1,-7⟩] = true := by decide +kernel
theorem test358W4 : four 1 1 (-3) 1 (-7) 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool358W4]
  exact run358W4

theorem test358W5 : four 1 1 (-3) 1 (-7) 9 = true := by decide +kernel
theorem test358W6 : four 1 1 (-3) 1 (-7) 13 = true := by decide +kernel
theorem checked358 : line 1 1 (-3) 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test358W0,test358W1,test358W2,test358W3,test358W4,test358W5,test358W6]
theorem checked107 : line (-3) (-3) 9 1 (-3) = true := by decide +kernel
theorem checked154 : line (-3) 1 (-3) (-3) (-11) = true := by decide +kernel
theorem checked214 : line (-3) 1 13 (-3) 5 = true := by decide +kernel
theorem checked267 : line 1 (-3) 1 (-3) (-7) = true := by decide +kernel
theorem checked319 : line 1 (-3) 13 1 5 = true := by decide +kernel
theorem checked407 : line 1 1 13 (-3) (-7) = true := by decide +kernel

end Pivot.Scalar
