import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test389W0 : four 1 1 5 1 5 (-11) = true := by decide +kernel
theorem test389W1 : four 1 1 5 1 5 (-7) = true := by decide +kernel
private theorem pool389W2 :
    pool ⟨1,1,1,1,1,1,5,1,5,-3⟩ false = [⟨1,-7,1,9⟩,⟨1,-7,9,1⟩,⟨1,-3,1,5⟩,⟨1,-3,5,1⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩,⟨1,9,-7,1⟩,⟨1,9,1,-7⟩] := by decide +kernel
private theorem run389W2 :
    run (-128) 5 ⟨52,100,84,84,60,52,156,52,156,-44⟩ [⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,5,1,-3⟩,⟨1,5,-3,1⟩] [⟨1,-7,1,9⟩,⟨1,-7,9,1⟩,⟨1,-3,1,5⟩,⟨1,-3,5,1⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩,⟨1,9,-7,1⟩,⟨1,9,1,-7⟩] = true := by decide +kernel
theorem test389W2 : four 1 1 5 1 5 (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool389W2]
  exact run389W2

theorem test389W3 : four 1 1 5 1 5 1 = true := by decide +kernel
private theorem pool389W4 :
    pool ⟨1,1,1,1,1,1,5,1,5,5⟩ false = [⟨-3,-7,-3,1⟩,⟨-3,-7,1,-3⟩,⟨-3,-3,-7,1⟩,⟨-3,-3,-3,5⟩,⟨-3,-3,1,-7⟩,⟨-3,-3,5,-3⟩,⟨-3,1,-7,-3⟩,⟨-3,1,-3,-7⟩,⟨-3,5,-3,-3⟩,⟨1,-7,-7,1⟩,⟨1,-7,1,-7⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,1,5⟩,⟨1,5,5,1⟩,⟨1,9,1,9⟩,⟨1,9,9,1⟩] := by decide +kernel
private theorem run389W4 :
    run 128 5 ⟨52,100,100,100,60,60,196,60,196,196⟩ [⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,5,1,5⟩,⟨1,5,5,1⟩] [⟨-3,-7,-3,1⟩,⟨-3,-7,1,-3⟩,⟨-3,-3,-7,1⟩,⟨-3,-3,-3,5⟩,⟨-3,-3,1,-7⟩,⟨-3,-3,5,-3⟩,⟨-3,1,-7,-3⟩,⟨-3,1,-3,-7⟩,⟨-3,5,-3,-3⟩,⟨1,-7,-7,1⟩,⟨1,-7,1,-7⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-3⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,1,5⟩,⟨1,5,5,1⟩,⟨1,9,1,9⟩,⟨1,9,9,1⟩] = true := by decide +kernel
theorem test389W4 : four 1 1 5 1 5 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool389W4]
  exact run389W4

private theorem pool389W5 :
    pool ⟨1,1,1,1,1,1,5,1,5,9⟩ false = [⟨1,-7,-3,-3⟩,⟨1,-3,-7,1⟩,⟨1,-3,1,-7⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,1,9⟩,⟨1,5,9,1⟩,⟨1,9,5,5⟩] := by decide +kernel
private theorem run389W5 :
    run 256 5 ⟨52,100,156,156,60,64,216,64,216,316⟩ [⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,5,1,9⟩,⟨1,5,9,1⟩] [⟨1,-7,-3,-3⟩,⟨1,-3,-7,1⟩,⟨1,-3,1,-7⟩,⟨1,1,-7,-7⟩,⟨1,1,-3,-3⟩,⟨1,1,1,1⟩,⟨1,1,5,5⟩,⟨1,1,9,9⟩,⟨1,5,1,9⟩,⟨1,5,9,1⟩,⟨1,9,5,5⟩] = true := by decide +kernel
theorem test389W5 : four 1 1 5 1 5 9 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool389W5]
  exact run389W5

theorem test389W6 : four 1 1 5 1 5 13 = true := by decide +kernel
theorem checked389 : line 1 1 5 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test389W0,test389W1,test389W2,test389W3,test389W4,test389W5,test389W6]

end Pivot.Scalar
