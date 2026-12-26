import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test261W0 : four 1 (-3) (-3) 1 (-3) (-11) = true := by decide +kernel
private theorem pool261W1 :
    pool ⟨1,1,1,1,1,-3,-3,1,-3,-7⟩ false = [⟨1,-3,-7,1⟩,⟨1,-3,1,5⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-7,-3⟩,⟨1,5,1,1⟩] := by decide +kernel
private theorem run261W1 :
    run 128 5 ⟨60,68,276,108,56,-160,-132,68,-48,-264⟩ [⟨1,1,-3,1⟩,⟨1,1,-3,-3⟩,⟨-3,-3,1,-7⟩,⟨1,-3,-7,1⟩] [⟨1,-3,-7,1⟩,⟨1,-3,1,5⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-7,-3⟩,⟨1,5,1,1⟩] = true := by decide +kernel
theorem test261W1 : four 1 (-3) (-3) 1 (-3) (-7) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool261W1]
  exact run261W1

private theorem pool261W2 :
    pool ⟨1,1,1,1,1,-3,-3,1,-3,-3⟩ false = [⟨1,-7,-3,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,5,5⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-3,1⟩,⟨1,5,5,-3⟩,⟨1,9,-3,1⟩] := by decide +kernel
private theorem run261W2 :
    run 128 5 ⟨60,68,236,68,56,-156,-144,56,-60,-144⟩ [⟨1,1,-3,1⟩,⟨1,1,-3,-3⟩,⟨-3,-3,1,-3⟩,⟨1,-3,-3,1⟩] [⟨1,-7,-3,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,5,5⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-3,1⟩,⟨1,5,5,-3⟩,⟨1,9,-3,1⟩] = true := by decide +kernel
theorem test261W2 : four 1 (-3) (-3) 1 (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool261W2]
  exact run261W2

private theorem pool261W3 :
    pool ⟨1,1,1,1,1,-3,-3,1,-3,1⟩ false = [⟨-3,1,5,1⟩,⟨1,-7,5,1⟩,⟨1,-3,-7,5⟩,⟨1,-3,1,1⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-7,1⟩,⟨1,5,1,-3⟩] := by decide +kernel
private theorem run261W3 :
    run 128 5 ⟨60,68,228,60,56,-152,-156,44,-72,-24⟩ [⟨1,1,-3,1⟩,⟨1,1,-3,-3⟩,⟨-3,-3,1,1⟩,⟨1,-3,1,1⟩] [⟨-3,1,5,1⟩,⟨1,-7,5,1⟩,⟨1,-3,-7,5⟩,⟨1,-3,1,1⟩,⟨1,1,-3,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,-3,1⟩,⟨1,1,-3,5⟩,⟨1,1,-3,9⟩,⟨1,5,-7,1⟩,⟨1,5,1,-3⟩] = true := by decide +kernel
theorem test261W3 : four 1 (-3) (-3) 1 (-3) 1 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool261W3]
  exact run261W3

theorem test261W4 : four 1 (-3) (-3) 1 (-3) 5 = true := by decide +kernel
theorem test261W5 : four 1 (-3) (-3) 1 (-3) 9 = true := by decide +kernel
theorem test261W6 : four 1 (-3) (-3) 1 (-3) 13 = true := by decide +kernel
theorem checked261 : line 1 (-3) (-3) 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test261W0,test261W1,test261W2,test261W3,test261W4,test261W5,test261W6]

end Pivot.Scalar
