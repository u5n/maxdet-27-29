import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

private theorem pool21 :
    pool ⟨1,1,1,1,1,1,-11,0,0,0⟩ true = [⟨1,-7,1,0⟩,⟨1,-3,1,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩] := by decide +kernel
private theorem run21 :
    run (-144) 6 ⟨51,171,171,28,39,39,-309,0,0,0⟩ [⟨1,1,1,0⟩,⟨1,1,-11,0⟩,⟨1,-11,1,0⟩] [⟨1,-7,1,0⟩,⟨1,-3,1,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩] = true := by decide +kernel
theorem checked021 : three 1 1 (-11) = true := by
  unfold three test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool21]
  exact run21

theorem test333W0 : four 1 1 (-11) 1 5 (-11) = true := by decide +kernel
theorem test333W1 : four 1 1 (-11) 1 5 (-7) = true := by decide +kernel
theorem test333W2 : four 1 1 (-11) 1 5 (-3) = true := by decide +kernel
theorem test333W3 : four 1 1 (-11) 1 5 1 = true := by decide +kernel
theorem test333W4 : four 1 1 (-11) 1 5 5 = true := by decide +kernel
theorem test333W5 : four 1 1 (-11) 1 5 9 = true := by decide +kernel
theorem test333W6 : four 1 1 (-11) 1 5 13 = true := by decide +kernel
theorem checked333 : line 1 1 (-11) 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test333W0,test333W1,test333W2,test333W3,test333W4,test333W5,test333W6]
theorem checked093 : line (-3) (-3) 5 1 (-3) = true := by decide +kernel
theorem checked049 : line (-3) (-3) (-7) 1 (-11) = true := by decide +kernel
theorem checked069 : line (-3) (-3) (-3) 1 13 = true := by decide +kernel
theorem checked105 : line (-3) (-3) 9 1 (-11) = true := by decide +kernel
theorem checked147 : line (-3) 1 (-7) 1 (-11) = true := by decide +kernel
theorem checked211 : line (-3) 1 13 (-3) (-7) = true := by decide +kernel
theorem checked262 : line 1 (-3) (-3) 1 1 = true := by decide +kernel
theorem checked316 : line 1 (-3) 13 1 (-7) = true := by decide +kernel
theorem checked402 : line 1 1 9 1 1 = true := by decide +kernel

end Pivot.Scalar
