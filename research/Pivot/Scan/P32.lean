import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test191W0 : four (-3) 1 5 1 (-3) (-11) = true := by decide +kernel
theorem test191W1 : four (-3) 1 5 1 (-3) (-7) = true := by decide +kernel
theorem test191W2 : four (-3) 1 5 1 (-3) (-3) = true := by decide +kernel
theorem test191W3 : four (-3) 1 5 1 (-3) 1 = true := by decide +kernel
theorem test191W4 : four (-3) 1 5 1 (-3) 5 = true := by decide +kernel
theorem test191W5 : four (-3) 1 5 1 (-3) 9 = true := by decide +kernel
theorem test191W6 : four (-3) 1 5 1 (-3) 13 = true := by decide +kernel
theorem checked191 : line (-3) 1 5 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test191W0,test191W1,test191W2,test191W3,test191W4,test191W5,test191W6]
theorem test172W0 : four (-3) 1 1 (-3) 5 (-11) = true := by decide +kernel
theorem test172W1 : four (-3) 1 1 (-3) 5 (-7) = true := by decide +kernel
theorem test172W2 : four (-3) 1 1 (-3) 5 (-3) = true := by decide +kernel
theorem test172W3 : four (-3) 1 1 (-3) 5 1 = true := by decide +kernel
theorem test172W4 : four (-3) 1 1 (-3) 5 5 = true := by decide +kernel
theorem test172W5 : four (-3) 1 1 (-3) 5 9 = true := by decide +kernel
theorem test172W6 : four (-3) 1 1 (-3) 5 13 = true := by decide +kernel
theorem checked172 : line (-3) 1 1 (-3) 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test172W0,test172W1,test172W2,test172W3,test172W4,test172W5,test172W6]
theorem checked378 : line 1 1 5 (-3) (-11) = true := by decide +kernel
theorem checked103 : line (-3) (-3) 9 (-3) 9 = true := by decide +kernel
theorem checked143 : line (-3) 1 (-7) (-3) 1 = true := by decide +kernel
theorem checked207 : line (-3) 1 9 1 5 = true := by decide +kernel
theorem checked256 : line 1 (-3) (-3) (-3) 5 = true := by decide +kernel
theorem checked312 : line 1 (-3) 13 (-3) 5 = true := by decide +kernel
theorem checked388 : line 1 1 5 1 1 = true := by decide +kernel

end Pivot.Scalar
