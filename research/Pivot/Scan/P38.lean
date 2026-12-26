import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test247W0 : four 1 (-3) (-7) 1 (-3) (-11) = true := by decide +kernel
theorem test247W1 : four 1 (-3) (-7) 1 (-3) (-7) = true := by decide +kernel
private theorem pool247W2 :
    pool ⟨1,1,1,1,1,-3,-7,1,-3,-3⟩ false = [⟨1,-7,-3,1⟩,⟨1,-3,-7,5⟩,⟨1,-3,-3,1⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,1⟩,⟨1,1,1,5⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩,⟨1,9,-3,1⟩] := by decide +kernel
private theorem run247W2 :
    run 128 5 ⟨60,108,276,68,68,-160,-264,56,-48,-132⟩ [⟨1,1,-3,1⟩,⟨1,1,-7,-3⟩,⟨-3,-7,1,-3⟩,⟨1,-3,-3,1⟩] [⟨1,-7,-3,1⟩,⟨1,-3,-7,5⟩,⟨1,-3,-3,1⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,1⟩,⟨1,1,1,5⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩,⟨1,9,-3,1⟩] = true := by decide +kernel
theorem test247W2 : four 1 (-3) (-7) 1 (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool247W2]
  exact run247W2

theorem test247W3 : four 1 (-3) (-7) 1 (-3) 1 = true := by decide +kernel
theorem test247W4 : four 1 (-3) (-7) 1 (-3) 5 = true := by decide +kernel
theorem test247W5 : four 1 (-3) (-7) 1 (-3) 9 = true := by decide +kernel
theorem test247W6 : four 1 (-3) (-7) 1 (-3) 13 = true := by decide +kernel
theorem checked247 : line 1 (-3) (-7) 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test247W0,test247W1,test247W2,test247W3,test247W4,test247W5,test247W6]
private theorem pool10 :
    pool ⟨1,1,1,1,-3,1,1,0,0,0⟩ true = [⟨-3,1,1,0⟩,⟨1,-11,1,0⟩,⟨1,-7,1,0⟩,⟨1,-7,5,0⟩,⟨1,-3,1,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,5,-7,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩] := by decide +kernel
private theorem run10 :
    run (-16) 6 ⟨59,219,51,28,-149,47,-33,0,0,0⟩ [⟨1,-3,1,0⟩,⟨-3,1,1,0⟩,⟨1,1,1,0⟩] [⟨-3,1,1,0⟩,⟨1,-11,1,0⟩,⟨1,-7,1,0⟩,⟨1,-7,5,0⟩,⟨1,-3,1,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,5,-7,0⟩,⟨1,5,1,0⟩,⟨1,9,1,0⟩] = true := by decide +kernel
theorem checked010 : three (-3) 1 1 = true := by
  unfold three test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool10]
  exact run10

theorem checked349 : line 1 1 (-7) 1 13 = true := by decide +kernel
theorem checked085 : line (-3) (-3) 5 (-3) (-7) = true := by decide +kernel
theorem checked123 : line (-3) (-3) 13 1 5 = true := by decide +kernel
theorem checked184 : line (-3) 1 5 (-3) (-3) = true := by decide +kernel
theorem checked230 : line 1 (-3) (-11) (-3) 13 = true := by decide +kernel
theorem checked293 : line 1 (-3) 5 1 13 = true := by decide +kernel
theorem checked355 : line 1 1 (-3) (-3) 9 = true := by decide +kernel
theorem checked003 : three (-3) (-3) 1 = true := by decide +kernel

end Pivot.Scalar
