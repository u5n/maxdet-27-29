import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test178W0 : four (-3) 1 1 1 1 (-11) = true := by decide +kernel
theorem test178W1 : four (-3) 1 1 1 1 (-7) = true := by decide +kernel
theorem test178W2 : four (-3) 1 1 1 1 (-3) = true := by decide +kernel
theorem test178W3 : four (-3) 1 1 1 1 1 = true := by decide +kernel
theorem test178W4 : four (-3) 1 1 1 1 5 = true := by decide +kernel
theorem test178W5 : four (-3) 1 1 1 1 9 = true := by decide +kernel
theorem test178W6 : four (-3) 1 1 1 1 13 = true := by decide +kernel
theorem checked178 : line (-3) 1 1 1 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test178W0,test178W1,test178W2,test178W3,test178W4,test178W5,test178W6]
theorem test357W0 : four 1 1 (-3) 1 (-11) (-11) = true := by decide +kernel
theorem test357W1 : four 1 1 (-3) 1 (-11) (-7) = true := by decide +kernel
theorem test357W2 : four 1 1 (-3) 1 (-11) (-3) = true := by decide +kernel
theorem test357W3 : four 1 1 (-3) 1 (-11) 1 = true := by decide +kernel
theorem test357W4 : four 1 1 (-3) 1 (-11) 5 = true := by decide +kernel
theorem test357W5 : four 1 1 (-3) 1 (-11) 9 = true := by decide +kernel
theorem test357W6 : four 1 1 (-3) 1 (-11) 13 = true := by decide +kernel
theorem checked357 : line 1 1 (-3) 1 (-11) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test357W0,test357W1,test357W2,test357W3,test357W4,test357W5,test357W6]
theorem checked161 : line (-3) 1 (-3) 1 (-11) = true := by decide +kernel
theorem checked186 : line (-3) 1 5 (-3) 5 = true := by decide +kernel
theorem checked232 : line 1 (-3) (-11) 1 (-7) = true := by decide +kernel
theorem checked295 : line 1 (-3) 9 (-3) (-7) = true := by decide +kernel
theorem checked360 : line 1 1 (-3) 1 1 = true := by decide +kernel
theorem checked009 : three (-3) 1 (-3) = true := by decide +kernel

end Pivot.Scalar
