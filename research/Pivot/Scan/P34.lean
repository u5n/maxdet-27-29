import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test260W0 : four 1 (-3) (-3) 1 (-7) (-11) = true := by decide +kernel
theorem test260W1 : four 1 (-3) (-3) 1 (-7) (-7) = true := by decide +kernel
theorem test260W2 : four 1 (-3) (-3) 1 (-7) (-3) = true := by decide +kernel
theorem test260W3 : four 1 (-3) (-3) 1 (-7) 1 = true := by decide +kernel
theorem test260W4 : four 1 (-3) (-3) 1 (-7) 5 = true := by decide +kernel
theorem test260W5 : four 1 (-3) (-3) 1 (-7) 9 = true := by decide +kernel
theorem test260W6 : four 1 (-3) (-3) 1 (-7) 13 = true := by decide +kernel
theorem checked260 : line 1 (-3) (-3) 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test260W0,test260W1,test260W2,test260W3,test260W4,test260W5,test260W6]
theorem test340W0 : four 1 1 (-7) (-3) 5 (-11) = true := by decide +kernel
theorem test340W1 : four 1 1 (-7) (-3) 5 (-7) = true := by decide +kernel
theorem test340W2 : four 1 1 (-7) (-3) 5 (-3) = true := by decide +kernel
theorem test340W3 : four 1 1 (-7) (-3) 5 1 = true := by decide +kernel
theorem test340W4 : four 1 1 (-7) (-3) 5 5 = true := by decide +kernel
theorem test340W5 : four 1 1 (-7) (-3) 5 9 = true := by decide +kernel
theorem test340W6 : four 1 1 (-7) (-3) 5 13 = true := by decide +kernel
theorem checked340 : line 1 1 (-7) (-3) 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test340W0,test340W1,test340W2,test340W3,test340W4,test340W5,test340W6]
theorem checked235 : line 1 (-3) (-11) 1 5 = true := by decide +kernel
theorem checked090 : line (-3) (-3) 5 (-3) 13 = true := by decide +kernel
theorem checked128 : line (-3) 1 (-11) (-3) (-3) = true := by decide +kernel
theorem checked194 : line (-3) 1 5 1 9 = true := by decide +kernel
theorem checked238 : line 1 (-3) (-7) (-3) (-11) = true := by decide +kernel
theorem checked299 : line 1 (-3) 9 (-3) 9 = true := by decide +kernel
theorem checked367 : line 1 1 1 (-3) 1 = true := by decide +kernel

end Pivot.Scalar
