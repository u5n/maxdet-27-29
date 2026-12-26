import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test394W0 : four 1 1 9 (-3) (-3) (-11) = true := by decide +kernel
theorem test394W1 : four 1 1 9 (-3) (-3) (-7) = true := by decide +kernel
theorem test394W2 : four 1 1 9 (-3) (-3) (-3) = true := by decide +kernel
theorem test394W3 : four 1 1 9 (-3) (-3) 1 = true := by decide +kernel
theorem test394W4 : four 1 1 9 (-3) (-3) 5 = true := by decide +kernel
theorem test394W5 : four 1 1 9 (-3) (-3) 9 = true := by decide +kernel
theorem test394W6 : four 1 1 9 (-3) (-3) 13 = true := by decide +kernel
theorem checked394 : line 1 1 9 (-3) (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test394W0,test394W1,test394W2,test394W3,test394W4,test394W5,test394W6]
theorem test393W0 : four 1 1 9 (-3) (-7) (-11) = true := by decide +kernel
theorem test393W1 : four 1 1 9 (-3) (-7) (-7) = true := by decide +kernel
theorem test393W2 : four 1 1 9 (-3) (-7) (-3) = true := by decide +kernel
theorem test393W3 : four 1 1 9 (-3) (-7) 1 = true := by decide +kernel
theorem test393W4 : four 1 1 9 (-3) (-7) 5 = true := by decide +kernel
theorem test393W5 : four 1 1 9 (-3) (-7) 9 = true := by decide +kernel
theorem test393W6 : four 1 1 9 (-3) (-7) 13 = true := by decide +kernel
theorem checked393 : line 1 1 9 (-3) (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test393W0,test393W1,test393W2,test393W3,test393W4,test393W5,test393W6]
theorem checked011 : three (-3) 1 5 = true := by decide +kernel
theorem checked052 : line (-3) (-3) (-7) 1 1 = true := by decide +kernel
theorem checked073 : line (-3) (-3) 1 (-3) 1 = true := by decide +kernel
theorem checked112 : line (-3) (-3) 13 (-3) (-11) = true := by decide +kernel
theorem checked166 : line (-3) 1 (-3) 1 9 = true := by decide +kernel
theorem checked219 : line (-3) 1 13 1 (-3) = true := by decide +kernel
theorem checked276 : line 1 (-3) 1 1 1 = true := by decide +kernel
theorem checked324 : line 1 1 (-11) (-3) (-3) = true := by decide +kernel
theorem checked412 : line 1 1 13 (-3) 13 = true := by decide +kernel

end Pivot.Scalar
