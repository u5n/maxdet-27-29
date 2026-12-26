import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test163W0 : four (-3) 1 (-3) 1 (-3) (-11) = true := by decide +kernel
theorem test163W1 : four (-3) 1 (-3) 1 (-3) (-7) = true := by decide +kernel
private theorem pool163W2 :
    pool ⟨1,1,1,1,-3,1,-3,1,-3,-3⟩ false = [⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,5,-3,5⟩,⟨1,5,5,-3⟩] := by decide +kernel
private theorem run163W2 :
    run 128 5 ⟨60,236,68,68,-156,56,-144,56,-144,-60⟩ [⟨1,-3,1,1⟩,⟨-3,1,-3,-3⟩,⟨1,-3,1,-3⟩,⟨1,-3,-3,1⟩] [⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,5,-3,5⟩,⟨1,5,5,-3⟩] = true := by decide +kernel
theorem test163W2 : four (-3) 1 (-3) 1 (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool163W2]
  exact run163W2

theorem test163W3 : four (-3) 1 (-3) 1 (-3) 1 = true := by decide +kernel
private theorem pool163W4 :
    pool ⟨1,1,1,1,-3,1,-3,1,-3,5⟩ false = [⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,5,-3,-3⟩,⟨1,5,5,5⟩] := by decide +kernel
private theorem run163W4 :
    run 128 5 ⟨60,236,84,84,-156,64,-168,64,-168,180⟩ [⟨1,-3,1,1⟩,⟨-3,1,-3,-3⟩,⟨1,-3,1,5⟩,⟨1,-3,5,1⟩] [⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,-7⟩,⟨1,-3,1,-3⟩,⟨1,-3,1,1⟩,⟨1,-3,1,5⟩,⟨1,-3,1,9⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,5,-3,-3⟩,⟨1,5,5,5⟩] = true := by decide +kernel
theorem test163W4 : four (-3) 1 (-3) 1 (-3) 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool163W4]
  exact run163W4

theorem test163W5 : four (-3) 1 (-3) 1 (-3) 9 = true := by decide +kernel
theorem test163W6 : four (-3) 1 (-3) 1 (-3) 13 = true := by decide +kernel
theorem checked163 : line (-3) 1 (-3) 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test163W0,test163W1,test163W2,test163W3,test163W4,test163W5,test163W6]

end Pivot.Scalar
