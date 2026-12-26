import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test351W0 : four 1 1 (-3) (-3) (-7) (-11) = true := by decide +kernel
theorem test351W1 : four 1 1 (-3) (-3) (-7) (-7) = true := by decide +kernel
private theorem pool351W2 :
    pool ⟨1,1,1,1,1,1,-3,-3,-7,-3⟩ false = [⟨1,-7,1,-3⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,-7⟩,⟨1,1,-3,-7⟩,⟨1,1,1,-3⟩,⟨1,1,5,1⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩,⟨1,9,1,-3⟩] := by decide +kernel
private theorem run351W2 :
    run 128 5 ⟨60,108,68,276,68,56,-48,-160,-264,-132⟩ [⟨1,1,1,-3⟩,⟨1,1,-3,-7⟩,⟨1,-3,1,-3⟩,⟨-3,-7,-3,1⟩] [⟨1,-7,1,-3⟩,⟨1,-3,1,-3⟩,⟨1,-3,5,-7⟩,⟨1,1,-3,-7⟩,⟨1,1,1,-3⟩,⟨1,1,5,1⟩,⟨1,5,-3,1⟩,⟨1,5,1,-3⟩,⟨1,9,1,-3⟩] = true := by decide +kernel
theorem test351W2 : four 1 1 (-3) (-3) (-7) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool351W2]
  exact run351W2

theorem test351W3 : four 1 1 (-3) (-3) (-7) 1 = true := by decide +kernel
theorem test351W4 : four 1 1 (-3) (-3) (-7) 5 = true := by decide +kernel
theorem test351W5 : four 1 1 (-3) (-3) (-7) 9 = true := by decide +kernel
theorem test351W6 : four 1 1 (-3) (-3) (-7) 13 = true := by decide +kernel
theorem checked351 : line 1 1 (-3) (-3) (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test351W0,test351W1,test351W2,test351W3,test351W4,test351W5,test351W6]
theorem test337W0 : four 1 1 (-7) (-3) (-7) (-11) = true := by decide +kernel
theorem test337W1 : four 1 1 (-7) (-3) (-7) (-7) = true := by decide +kernel
theorem test337W2 : four 1 1 (-7) (-3) (-7) (-3) = true := by decide +kernel
theorem test337W3 : four 1 1 (-7) (-3) (-7) 1 = true := by decide +kernel
theorem test337W4 : four 1 1 (-7) (-3) (-7) 5 = true := by decide +kernel
theorem test337W5 : four 1 1 (-7) (-3) (-7) 9 = true := by decide +kernel
theorem test337W6 : four 1 1 (-7) (-3) (-7) 13 = true := by decide +kernel
theorem checked337 : line 1 1 (-7) (-3) (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test337W0,test337W1,test337W2,test337W3,test337W4,test337W5,test337W6]
theorem checked018 : three 1 (-3) 5 = true := by decide +kernel
theorem checked051 : line (-3) (-3) (-7) 1 (-3) = true := by decide +kernel
theorem checked071 : line (-3) (-3) 1 (-3) (-7) = true := by decide +kernel
theorem checked110 : line (-3) (-3) 9 1 9 = true := by decide +kernel
theorem checked159 : line (-3) 1 (-3) (-3) 9 = true := by decide +kernel
theorem checked217 : line (-3) 1 13 1 (-11) = true := by decide +kernel
theorem checked272 : line 1 (-3) 1 (-3) 13 = true := by decide +kernel
theorem checked322 : line 1 1 (-11) (-3) (-11) = true := by decide +kernel
theorem checked410 : line 1 1 13 (-3) 5 = true := by decide +kernel

end Pivot.Scalar
