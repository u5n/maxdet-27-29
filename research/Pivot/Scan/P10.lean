import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test263W0 : four 1 (-3) (-3) 1 5 (-11) = true := by decide +kernel
private theorem pool263W1 :
    pool ⟨1,1,1,1,1,-3,-3,1,5,-7⟩ false = [⟨1,-3,-7,-3⟩,⟨1,-3,1,1⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-7,1⟩,⟨1,5,1,5⟩] := by decide +kernel
private theorem run263W1 :
    run 128 5 ⟨60,84,276,124,64,-160,-188,76,192,-288⟩ [⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨-3,-3,1,-7⟩,⟨1,5,-7,1⟩] [⟨1,-3,-7,-3⟩,⟨1,-3,1,1⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-7,1⟩,⟨1,5,1,5⟩] = true := by decide +kernel
theorem test263W1 : four 1 (-3) (-3) 1 5 (-7) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool263W1]
  exact run263W1

private theorem pool263W2 :
    pool ⟨1,1,1,1,1,-3,-3,1,5,-3⟩ false = [⟨1,-7,-3,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,5,-3⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-3,1⟩,⟨1,5,5,5⟩,⟨1,9,-3,1⟩] := by decide +kernel
private theorem run263W2 :
    run 128 5 ⟨60,84,236,84,64,-156,-168,64,180,-168⟩ [⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨-3,-3,1,-3⟩,⟨1,5,-3,1⟩] [⟨1,-7,-3,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,5,-3⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-3,1⟩,⟨1,5,5,5⟩,⟨1,9,-3,1⟩] = true := by decide +kernel
theorem test263W2 : four 1 (-3) (-3) 1 5 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool263W2]
  exact run263W2

private theorem pool263W3 :
    pool ⟨1,1,1,1,1,-3,-3,1,5,1⟩ false = [⟨1,-3,-7,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-7,5⟩,⟨1,5,1,1⟩] := by decide +kernel
private theorem run263W3 :
    run 128 5 ⟨60,84,228,76,64,-152,-148,52,168,-48⟩ [⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨-3,-3,1,1⟩,⟨1,5,1,1⟩] [⟨1,-3,-7,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-7,5⟩,⟨1,5,1,1⟩] = true := by decide +kernel
theorem test263W3 : four 1 (-3) (-3) 1 5 1 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool263W3]
  exact run263W3

theorem test263W4 : four 1 (-3) (-3) 1 5 5 = true := by decide +kernel
theorem test263W5 : four 1 (-3) (-3) 1 5 9 = true := by decide +kernel
theorem test263W6 : four 1 (-3) (-3) 1 5 13 = true := by decide +kernel
theorem checked263 : line 1 (-3) (-3) 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test263W0,test263W1,test263W2,test263W3,test263W4,test263W5,test263W6]

end Pivot.Scalar
