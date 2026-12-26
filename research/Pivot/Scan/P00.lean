import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test359W0 : four 1 1 (-3) 1 (-3) (-11) = true := by decide +kernel
theorem test359W1 : four 1 1 (-3) 1 (-3) (-7) = true := by decide +kernel
private theorem pool359W2 :
    pool ⟨1,1,1,1,1,1,-3,1,-3,-3⟩ false = [⟨-3,1,1,5⟩,⟨-3,1,5,1⟩,⟨-3,5,1,1⟩,⟨1,-7,-7,1⟩,⟨1,-7,1,-7⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,1,5⟩,⟨1,5,5,1⟩,⟨1,9,1,9⟩,⟨1,9,9,1⟩] := by decide +kernel
private theorem run359W2 :
    run (-128) 5 ⟨52,68,68,68,44,44,-60,44,-60,-60⟩ [⟨1,1,1,1⟩,⟨1,1,-3,-3⟩,⟨1,-3,1,-3⟩,⟨1,-3,-3,1⟩] [⟨-3,1,1,5⟩,⟨-3,1,5,1⟩,⟨-3,5,1,1⟩,⟨1,-7,-7,1⟩,⟨1,-7,1,-7⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,1,5⟩,⟨1,5,5,1⟩,⟨1,9,1,9⟩,⟨1,9,9,1⟩] = true := by decide +kernel
theorem test359W2 : four 1 1 (-3) 1 (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool359W2]
  exact run359W2

theorem test359W3 : four 1 1 (-3) 1 (-3) 1 = true := by decide +kernel
private theorem pool359W4 :
    pool ⟨1,1,1,1,1,1,-3,1,-3,5⟩ false = [⟨-3,-7,-7,-3⟩,⟨-3,-7,-3,-7⟩,⟨-3,-3,-7,1⟩,⟨-3,-3,-3,5⟩,⟨-3,-3,1,-7⟩,⟨-3,-3,5,-3⟩,⟨-3,1,-3,1⟩,⟨-3,1,1,-3⟩,⟨-3,5,-3,-3⟩,⟨1,-7,1,9⟩,⟨1,-7,9,1⟩,⟨1,-3,1,5⟩,⟨1,-3,5,1⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩,⟨1,9,-7,1⟩,⟨1,9,1,-7⟩] := by decide +kernel
private theorem run359W4 :
    run 128 5 ⟨52,68,84,84,44,52,-84,52,-84,180⟩ [⟨1,1,1,1⟩,⟨1,1,-3,-3⟩,⟨1,-3,1,5⟩,⟨1,-3,5,1⟩] [⟨-3,-7,-7,-3⟩,⟨-3,-7,-3,-7⟩,⟨-3,-3,-7,1⟩,⟨-3,-3,-3,5⟩,⟨-3,-3,1,-7⟩,⟨-3,-3,5,-3⟩,⟨-3,1,-3,1⟩,⟨-3,1,1,-3⟩,⟨-3,5,-3,-3⟩,⟨1,-7,1,9⟩,⟨1,-7,9,1⟩,⟨1,-3,1,5⟩,⟨1,-3,5,1⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩,⟨1,9,-7,1⟩,⟨1,9,1,-7⟩] = true := by decide +kernel
theorem test359W4 : four 1 1 (-3) 1 (-3) 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool359W4]
  exact run359W4

private theorem pool359W5 :
    pool ⟨1,1,1,1,1,1,-3,1,-3,9⟩ false = [⟨1,-7,5,5⟩,⟨1,-3,1,9⟩,⟨1,-3,9,1⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,-7,1⟩,⟨1,5,1,-7⟩,⟨1,9,-3,-3⟩] := by decide +kernel
private theorem run359W5 :
    run 256 5 ⟨52,68,140,140,44,56,-96,56,-96,300⟩ [⟨1,1,1,1⟩,⟨1,1,-3,-3⟩,⟨1,-3,1,9⟩,⟨1,-3,9,1⟩] [⟨1,-7,5,5⟩,⟨1,-3,1,9⟩,⟨1,-3,9,1⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,-7,1⟩,⟨1,5,1,-7⟩,⟨1,9,-3,-3⟩] = true := by decide +kernel
theorem test359W5 : four 1 1 (-3) 1 (-3) 9 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool359W5]
  exact run359W5

theorem test359W6 : four 1 1 (-3) 1 (-3) 13 = true := by decide +kernel
theorem checked359 : line 1 1 (-3) 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test359W0,test359W1,test359W2,test359W3,test359W4,test359W5,test359W6]

end Pivot.Scalar
