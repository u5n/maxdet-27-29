import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test400W0 : four 1 1 9 1 (-7) (-11) = true := by decide +kernel
private theorem pool400W1 :
    pool ⟨1,1,1,1,1,1,9,1,-7,-7⟩ false = [⟨1,-3,-3,1⟩,⟨1,-3,1,5⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,5,1,-3⟩,⟨1,5,5,1⟩] := by decide +kernel
private theorem run400W1 :
    run 1024 5 ⟨52,180,180,148,52,52,340,36,-252,-252⟩ [⟨1,1,1,1⟩,⟨1,1,9,-7⟩,⟨1,9,1,-7⟩,⟨1,-7,-7,1⟩] [⟨1,-3,-3,1⟩,⟨1,-3,1,5⟩,⟨1,1,-3,5⟩,⟨1,1,1,1⟩,⟨1,1,5,-3⟩,⟨1,5,1,-3⟩,⟨1,5,5,1⟩] = true := by decide +kernel
theorem test400W1 : four 1 1 9 1 (-7) (-7) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool400W1]
  exact run400W1

theorem test400W2 : four 1 1 9 1 (-7) (-3) = true := by decide +kernel
theorem test400W3 : four 1 1 9 1 (-7) 1 = true := by decide +kernel
theorem test400W4 : four 1 1 9 1 (-7) 5 = true := by decide +kernel
theorem test400W5 : four 1 1 9 1 (-7) 9 = true := by decide +kernel
theorem test400W6 : four 1 1 9 1 (-7) 13 = true := by decide +kernel
theorem checked400 : line 1 1 9 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test400W0,test400W1,test400W2,test400W3,test400W4,test400W5,test400W6]
theorem test417W0 : four 1 1 13 1 5 (-11) = true := by decide +kernel
theorem test417W1 : four 1 1 13 1 5 (-7) = true := by decide +kernel
theorem test417W2 : four 1 1 13 1 5 (-3) = true := by decide +kernel
theorem test417W3 : four 1 1 13 1 5 1 = true := by decide +kernel
theorem test417W4 : four 1 1 13 1 5 5 = true := by decide +kernel
theorem test417W5 : four 1 1 13 1 5 9 = true := by decide +kernel
theorem test417W6 : four 1 1 13 1 5 13 = true := by decide +kernel
theorem checked417 : line 1 1 13 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test417W0,test417W1,test417W2,test417W3,test417W4,test417W5,test417W6]
theorem checked032 : line (-3) (-3) (-11) (-3) 5 = true := by decide +kernel
theorem checked042 : line (-3) (-3) (-7) (-3) (-11) = true := by decide +kernel
theorem checked056 : line (-3) (-3) (-3) (-3) (-11) = true := by decide +kernel
theorem checked078 : line (-3) (-3) 1 1 (-7) = true := by decide +kernel
theorem checked118 : line (-3) (-3) 13 (-3) 13 = true := by decide +kernel
theorem checked174 : line (-3) 1 1 (-3) 13 = true := by decide +kernel
theorem checked225 : line 1 (-3) (-11) (-3) (-7) = true := by decide +kernel
theorem checked284 : line 1 (-3) 5 (-3) 5 = true := by decide +kernel
theorem checked332 : line 1 1 (-11) 1 1 = true := by decide +kernel
theorem checked019 : three 1 (-3) 9 = true := by decide +kernel

end Pivot.Scalar
