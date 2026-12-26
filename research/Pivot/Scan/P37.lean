import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test354W0 : four 1 1 (-3) (-3) 5 (-11) = true := by decide +kernel
theorem test354W1 : four 1 1 (-3) (-3) 5 (-7) = true := by decide +kernel
theorem test354W2 : four 1 1 (-3) (-3) 5 (-3) = true := by decide +kernel
theorem test354W3 : four 1 1 (-3) (-3) 5 1 = true := by decide +kernel
theorem test354W4 : four 1 1 (-3) (-3) 5 5 = true := by decide +kernel
theorem test354W5 : four 1 1 (-3) (-3) 5 9 = true := by decide +kernel
theorem test354W6 : four 1 1 (-3) (-3) 5 13 = true := by decide +kernel
theorem checked354 : line 1 1 (-3) (-3) 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test354W0,test354W1,test354W2,test354W3,test354W4,test354W5,test354W6]
private theorem pool17 :
    pool ⟨1,1,1,1,1,-3,1,0,0,0⟩ true = [⟨-3,1,1,0⟩,⟨1,-7,5,0⟩,⟨1,-3,1,0⟩,⟨1,1,-11,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,5,-7,0⟩] := by decide +kernel
private theorem run17 :
    run (-16) 6 ⟨59,51,219,28,47,-149,-33,0,0,0⟩ [⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨-3,1,1,0⟩] [⟨-3,1,1,0⟩,⟨1,-7,5,0⟩,⟨1,-3,1,0⟩,⟨1,1,-11,0⟩,⟨1,1,-7,0⟩,⟨1,1,-3,0⟩,⟨1,1,1,0⟩,⟨1,1,5,0⟩,⟨1,1,9,0⟩,⟨1,5,-7,0⟩] = true := by decide +kernel
theorem checked017 : three 1 (-3) 1 = true := by
  unfold three test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool17]
  exact run17

theorem checked136 : line (-3) 1 (-11) 1 1 = true := by decide +kernel
theorem checked091 : line (-3) (-3) 5 1 (-11) = true := by decide +kernel
theorem checked129 : line (-3) 1 (-11) (-3) 1 = true := by decide +kernel
theorem checked195 : line (-3) 1 5 1 13 = true := by decide +kernel
theorem checked239 : line 1 (-3) (-7) (-3) (-7) = true := by decide +kernel
theorem checked300 : line 1 (-3) 9 (-3) 13 = true := by decide +kernel
theorem checked368 : line 1 1 1 (-3) 5 = true := by decide +kernel

end Pivot.Scalar
