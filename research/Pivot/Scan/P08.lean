import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test352W0 : four 1 1 (-3) (-3) (-3) (-11) = true := by decide +kernel
private theorem pool352W1 :
    pool ⟨1,1,1,1,1,1,-3,-3,-3,-7⟩ false = [⟨1,-3,1,-7⟩,⟨1,-3,5,1⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,-3,-7⟩,⟨1,5,1,1⟩] := by decide +kernel
private theorem run352W1 :
    run 128 5 ⟨60,68,108,276,56,68,-48,-160,-132,-264⟩ [⟨1,1,1,-3⟩,⟨1,1,-3,-3⟩,⟨1,-3,1,-7⟩,⟨-3,-3,-7,1⟩] [⟨1,-3,1,-7⟩,⟨1,-3,5,1⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,-3,-7⟩,⟨1,5,1,1⟩] = true := by decide +kernel
theorem test352W1 : four 1 1 (-3) (-3) (-3) (-7) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool352W1]
  exact run352W1

private theorem pool352W2 :
    pool ⟨1,1,1,1,1,1,-3,-3,-3,-3⟩ false = [⟨1,-7,1,-3⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,5⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,-3,5⟩,⟨1,5,1,-3⟩,⟨1,9,1,-3⟩] := by decide +kernel
private theorem run352W2 :
    run 128 5 ⟨60,68,68,236,56,56,-60,-156,-144,-144⟩ [⟨1,1,1,-3⟩,⟨1,1,-3,-3⟩,⟨1,-3,1,-3⟩,⟨-3,-3,-3,1⟩] [⟨1,-7,1,-3⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,5⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,-3,5⟩,⟨1,5,1,-3⟩,⟨1,9,1,-3⟩] = true := by decide +kernel
theorem test352W2 : four 1 1 (-3) (-3) (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool352W2]
  exact run352W2

private theorem pool352W3 :
    pool ⟨1,1,1,1,1,1,-3,-3,-3,1⟩ false = [⟨-3,1,1,5⟩,⟨1,-7,1,5⟩,⟨1,-3,1,1⟩,⟨1,-3,5,-7⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,-3,1⟩,⟨1,5,1,-7⟩] := by decide +kernel
private theorem run352W3 :
    run 128 5 ⟨60,68,60,228,56,44,-72,-152,-156,-24⟩ [⟨1,1,1,-3⟩,⟨1,1,-3,-3⟩,⟨1,-3,1,1⟩,⟨-3,-3,1,1⟩] [⟨-3,1,1,5⟩,⟨1,-7,1,5⟩,⟨1,-3,1,1⟩,⟨1,-3,5,-7⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,-3,1⟩,⟨1,5,1,-7⟩] = true := by decide +kernel
theorem test352W3 : four 1 1 (-3) (-3) (-3) 1 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool352W3]
  exact run352W3

theorem test352W4 : four 1 1 (-3) (-3) (-3) 5 = true := by decide +kernel
theorem test352W5 : four 1 1 (-3) (-3) (-3) 9 = true := by decide +kernel
theorem test352W6 : four 1 1 (-3) (-3) (-3) 13 = true := by decide +kernel
theorem checked352 : line 1 1 (-3) (-3) (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test352W0,test352W1,test352W2,test352W3,test352W4,test352W5,test352W6]

end Pivot.Scalar
