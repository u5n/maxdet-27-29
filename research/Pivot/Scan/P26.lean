import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test149W0 : four (-3) 1 (-7) 1 (-3) (-11) = true := by decide +kernel
theorem test149W1 : four (-3) 1 (-7) 1 (-3) (-7) = true := by decide +kernel
private theorem pool149W2 :
    pool ⟨1,1,1,1,-3,1,-7,1,-3,-3⟩ false = [⟨1,-7,-3,5⟩,⟨1,-7,1,-3⟩,⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,1⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,1,1,5⟩,⟨1,1,5,-3⟩] := by decide +kernel
private theorem run149W2 :
    run 128 5 ⟨60,276,108,68,-160,68,-264,56,-132,-48⟩ [⟨1,-3,1,1⟩,⟨-3,1,-7,-3⟩,⟨1,-7,1,-3⟩,⟨1,-3,-3,1⟩] [⟨1,-7,-3,5⟩,⟨1,-7,1,-3⟩,⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,1⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,1,1,5⟩,⟨1,1,5,-3⟩] = true := by decide +kernel
theorem test149W2 : four (-3) 1 (-7) 1 (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool149W2]
  exact run149W2

theorem test149W3 : four (-3) 1 (-7) 1 (-3) 1 = true := by decide +kernel
private theorem pool149W4 :
    pool ⟨1,1,1,1,-3,1,-7,1,-3,5⟩ false = [⟨1,-7,-3,-3⟩,⟨1,-7,1,5⟩,⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,1⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,1,1,-3⟩,⟨1,1,5,5⟩] := by decide +kernel
private theorem run149W4 :
    run 128 5 ⟨60,276,124,84,-160,76,-288,64,-188,192⟩ [⟨1,-3,1,1⟩,⟨-3,1,-7,-3⟩,⟨1,-7,1,5⟩,⟨1,-3,5,1⟩] [⟨1,-7,-3,-3⟩,⟨1,-7,1,5⟩,⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,1⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,1,1,-3⟩,⟨1,1,5,5⟩] = true := by decide +kernel
theorem test149W4 : four (-3) 1 (-7) 1 (-3) 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool149W4]
  exact run149W4

theorem test149W5 : four (-3) 1 (-7) 1 (-3) 9 = true := by decide +kernel
theorem test149W6 : four (-3) 1 (-7) 1 (-3) 13 = true := by decide +kernel
theorem checked149 : line (-3) 1 (-7) 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test149W0,test149W1,test149W2,test149W3,test149W4,test149W5,test149W6]
theorem test330W0 : four 1 1 (-11) 1 (-7) (-11) = true := by decide +kernel
theorem test330W1 : four 1 1 (-11) 1 (-7) (-7) = true := by decide +kernel
theorem test330W2 : four 1 1 (-11) 1 (-7) (-3) = true := by decide +kernel
theorem test330W3 : four 1 1 (-11) 1 (-7) 1 = true := by decide +kernel
theorem test330W4 : four 1 1 (-11) 1 (-7) 5 = true := by decide +kernel
theorem test330W5 : four 1 1 (-11) 1 (-7) 9 = true := by decide +kernel
theorem test330W6 : four 1 1 (-11) 1 (-7) 13 = true := by decide +kernel
theorem checked330 : line 1 1 (-11) 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test330W0,test330W1,test330W2,test330W3,test330W4,test330W5,test330W6]
theorem checked037 : line (-3) (-3) (-11) 1 (-3) = true := by decide +kernel
theorem checked047 : line (-3) (-3) (-7) (-3) 9 = true := by decide +kernel
theorem checked067 : line (-3) (-3) (-3) 1 5 = true := by decide +kernel
theorem checked101 : line (-3) (-3) 9 (-3) 1 = true := by decide +kernel
theorem checked141 : line (-3) 1 (-7) (-3) (-7) = true := by decide +kernel
theorem checked205 : line (-3) 1 9 1 (-3) = true := by decide +kernel
theorem checked253 : line 1 (-3) (-3) (-3) (-7) = true := by decide +kernel
theorem checked310 : line 1 (-3) 13 (-3) (-3) = true := by decide +kernel
theorem checked383 : line 1 1 5 (-3) 9 = true := by decide +kernel

end Pivot.Scalar
