import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test278W0 : four 1 (-3) 1 1 9 (-11) = true := by decide +kernel
theorem test278W1 : four 1 (-3) 1 1 9 (-7) = true := by decide +kernel
theorem test278W2 : four 1 (-3) 1 1 9 (-3) = true := by decide +kernel
theorem test278W3 : four 1 (-3) 1 1 9 1 = true := by decide +kernel
theorem test278W4 : four 1 (-3) 1 1 9 5 = true := by decide +kernel
theorem test278W5 : four 1 (-3) 1 1 9 9 = true := by decide +kernel
theorem test278W6 : four 1 (-3) 1 1 9 13 = true := by decide +kernel
theorem checked278 : line 1 (-3) 1 1 9 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test278W0,test278W1,test278W2,test278W3,test278W4,test278W5,test278W6]
theorem test363W0 : four 1 1 (-3) 1 13 (-11) = true := by decide +kernel
theorem test363W1 : four 1 1 (-3) 1 13 (-7) = true := by decide +kernel
theorem test363W2 : four 1 1 (-3) 1 13 (-3) = true := by decide +kernel
theorem test363W3 : four 1 1 (-3) 1 13 1 = true := by decide +kernel
theorem test363W4 : four 1 1 (-3) 1 13 5 = true := by decide +kernel
theorem test363W5 : four 1 1 (-3) 1 13 9 = true := by decide +kernel
theorem test363W6 : four 1 1 (-3) 1 13 13 = true := by decide +kernel
theorem checked363 : line 1 1 (-3) 1 13 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test363W0,test363W1,test363W2,test363W3,test363W4,test363W5,test363W6]
theorem checked269 : line 1 (-3) 1 (-3) 1 = true := by decide +kernel
theorem checked062 : line (-3) (-3) (-3) (-3) 13 = true := by decide +kernel
theorem checked089 : line (-3) (-3) 5 (-3) 9 = true := by decide +kernel
theorem checked127 : line (-3) 1 (-11) (-3) (-7) = true := by decide +kernel
theorem checked189 : line (-3) 1 5 1 (-11) = true := by decide +kernel
theorem checked237 : line 1 (-3) (-11) 1 13 = true := by decide +kernel
theorem checked298 : line 1 (-3) 9 (-3) 5 = true := by decide +kernel
theorem checked366 : line 1 1 1 (-3) (-3) = true := by decide +kernel

end Pivot.Scalar
