import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test395W0 : four 1 1 9 (-3) 1 (-11) = true := by decide +kernel
theorem test395W1 : four 1 1 9 (-3) 1 (-7) = true := by decide +kernel
theorem test395W2 : four 1 1 9 (-3) 1 (-3) = true := by decide +kernel
theorem test395W3 : four 1 1 9 (-3) 1 1 = true := by decide +kernel
theorem test395W4 : four 1 1 9 (-3) 1 5 = true := by decide +kernel
theorem test395W5 : four 1 1 9 (-3) 1 9 = true := by decide +kernel
theorem test395W6 : four 1 1 9 (-3) 1 13 = true := by decide +kernel
theorem checked395 : line 1 1 9 (-3) 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test395W0,test395W1,test395W2,test395W3,test395W4,test395W5,test395W6]
theorem test385W0 : four 1 1 5 1 (-11) (-11) = true := by decide +kernel
theorem test385W1 : four 1 1 5 1 (-11) (-7) = true := by decide +kernel
theorem test385W2 : four 1 1 5 1 (-11) (-3) = true := by decide +kernel
theorem test385W3 : four 1 1 5 1 (-11) 1 = true := by decide +kernel
theorem test385W4 : four 1 1 5 1 (-11) 5 = true := by decide +kernel
theorem test385W5 : four 1 1 5 1 (-11) 9 = true := by decide +kernel
theorem test385W6 : four 1 1 5 1 (-11) 13 = true := by decide +kernel
theorem checked385 : line 1 1 5 1 (-11) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test385W0,test385W1,test385W2,test385W3,test385W4,test385W5,test385W6]
theorem checked079 : line (-3) (-3) 1 1 (-3) = true := by decide +kernel
theorem checked059 : line (-3) (-3) (-3) (-3) 1 = true := by decide +kernel
theorem checked083 : line (-3) (-3) 1 1 13 = true := by decide +kernel
theorem checked121 : line (-3) (-3) 13 1 (-3) = true := by decide +kernel
theorem checked182 : line (-3) 1 5 (-3) (-11) = true := by decide +kernel
theorem checked228 : line 1 (-3) (-11) (-3) 5 = true := by decide +kernel
theorem checked287 : line 1 (-3) 5 1 (-11) = true := by decide +kernel
theorem checked341 : line 1 1 (-7) (-3) 9 = true := by decide +kernel
theorem checked000 : three (-3) (-3) (-11) = true := by decide +kernel
theorem checked013 : three (-3) 1 13 = true := by decide +kernel

end Pivot.Scalar
