import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test264W0 : four 1 (-3) (-3) 1 9 (-11) = true := by decide +kernel
theorem test264W1 : four 1 (-3) (-3) 1 9 (-7) = true := by decide +kernel
theorem test264W2 : four 1 (-3) (-3) 1 9 (-3) = true := by decide +kernel
theorem test264W3 : four 1 (-3) (-3) 1 9 1 = true := by decide +kernel
theorem test264W4 : four 1 (-3) (-3) 1 9 5 = true := by decide +kernel
theorem test264W5 : four 1 (-3) (-3) 1 9 9 = true := by decide +kernel
theorem test264W6 : four 1 (-3) (-3) 1 9 13 = true := by decide +kernel
theorem checked264 : line 1 (-3) (-3) 1 9 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test264W0,test264W1,test264W2,test264W3,test264W4,test264W5,test264W6]
theorem test250W0 : four 1 (-3) (-7) 1 9 (-11) = true := by decide +kernel
theorem test250W1 : four 1 (-3) (-7) 1 9 (-7) = true := by decide +kernel
theorem test250W2 : four 1 (-3) (-7) 1 9 (-3) = true := by decide +kernel
theorem test250W3 : four 1 (-3) (-7) 1 9 1 = true := by decide +kernel
theorem test250W4 : four 1 (-3) (-7) 1 9 5 = true := by decide +kernel
theorem test250W5 : four 1 (-3) (-7) 1 9 9 = true := by decide +kernel
theorem test250W6 : four 1 (-3) (-7) 1 9 13 = true := by decide +kernel
theorem checked250 : line 1 (-3) (-7) 1 9 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test250W0,test250W1,test250W2,test250W3,test250W4,test250W5,test250W6]
theorem checked027 : three 1 1 13 = true := by decide +kernel
theorem checked099 : line (-3) (-3) 9 (-3) (-7) = true := by decide +kernel
theorem checked139 : line (-3) 1 (-11) 1 13 = true := by decide +kernel
theorem checked203 : line (-3) 1 9 1 (-11) = true := by decide +kernel
theorem checked251 : line 1 (-3) (-7) 1 13 = true := by decide +kernel
theorem checked308 : line 1 (-3) 13 (-3) (-11) = true := by decide +kernel
theorem checked376 : line 1 1 1 1 9 = true := by decide +kernel

end Pivot.Scalar
