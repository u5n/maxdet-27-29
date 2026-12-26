import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test382W0 : four 1 1 5 (-3) 5 (-11) = true := by decide +kernel
theorem test382W1 : four 1 1 5 (-3) 5 (-7) = true := by decide +kernel
theorem test382W2 : four 1 1 5 (-3) 5 (-3) = true := by decide +kernel
theorem test382W3 : four 1 1 5 (-3) 5 1 = true := by decide +kernel
theorem test382W4 : four 1 1 5 (-3) 5 5 = true := by decide +kernel
theorem test382W5 : four 1 1 5 (-3) 5 9 = true := by decide +kernel
theorem test382W6 : four 1 1 5 (-3) 5 13 = true := by decide +kernel
theorem checked382 : line 1 1 5 (-3) 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test382W0,test382W1,test382W2,test382W3,test382W4,test382W5,test382W6]
theorem test246W0 : four 1 (-3) (-7) 1 (-7) (-11) = true := by decide +kernel
theorem test246W1 : four 1 (-3) (-7) 1 (-7) (-7) = true := by decide +kernel
theorem test246W2 : four 1 (-3) (-7) 1 (-7) (-3) = true := by decide +kernel
theorem test246W3 : four 1 (-3) (-7) 1 (-7) 1 = true := by decide +kernel
theorem test246W4 : four 1 (-3) (-7) 1 (-7) 5 = true := by decide +kernel
theorem test246W5 : four 1 (-3) (-7) 1 (-7) 9 = true := by decide +kernel
theorem test246W6 : four 1 (-3) (-7) 1 (-7) 13 = true := by decide +kernel
theorem checked246 : line 1 (-3) (-7) 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test246W0,test246W1,test246W2,test246W3,test246W4,test246W5,test246W6]
theorem checked015 : three 1 (-3) (-7) = true := by decide +kernel
theorem checked104 : line (-3) (-3) 9 (-3) 13 = true := by decide +kernel
theorem checked144 : line (-3) 1 (-7) (-3) 5 = true := by decide +kernel
theorem checked208 : line (-3) 1 9 1 9 = true := by decide +kernel
theorem checked257 : line 1 (-3) (-3) (-3) 9 = true := by decide +kernel
theorem checked313 : line 1 (-3) 13 (-3) 9 = true := by decide +kernel
theorem checked392 : line 1 1 9 (-3) (-11) = true := by decide +kernel

end Pivot.Scalar
