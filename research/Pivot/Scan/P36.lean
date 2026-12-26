import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test289W0 : four 1 (-3) 5 1 (-3) (-11) = true := by decide +kernel
theorem test289W1 : four 1 (-3) 5 1 (-3) (-7) = true := by decide +kernel
theorem test289W2 : four 1 (-3) 5 1 (-3) (-3) = true := by decide +kernel
theorem test289W3 : four 1 (-3) 5 1 (-3) 1 = true := by decide +kernel
theorem test289W4 : four 1 (-3) 5 1 (-3) 5 = true := by decide +kernel
theorem test289W5 : four 1 (-3) 5 1 (-3) 9 = true := by decide +kernel
theorem test289W6 : four 1 (-3) 5 1 (-3) 13 = true := by decide +kernel
theorem checked289 : line 1 (-3) 5 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test289W0,test289W1,test289W2,test289W3,test289W4,test289W5,test289W6]
theorem test288W0 : four 1 (-3) 5 1 (-7) (-11) = true := by decide +kernel
theorem test288W1 : four 1 (-3) 5 1 (-7) (-7) = true := by decide +kernel
theorem test288W2 : four 1 (-3) 5 1 (-7) (-3) = true := by decide +kernel
theorem test288W3 : four 1 (-3) 5 1 (-7) 1 = true := by decide +kernel
theorem test288W4 : four 1 (-3) 5 1 (-7) 5 = true := by decide +kernel
theorem test288W5 : four 1 (-3) 5 1 (-7) 9 = true := by decide +kernel
theorem test288W6 : four 1 (-3) 5 1 (-7) 13 = true := by decide +kernel
theorem checked288 : line 1 (-3) 5 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test288W0,test288W1,test288W2,test288W3,test288W4,test288W5,test288W6]
theorem checked080 : line (-3) (-3) 1 1 1 = true := by decide +kernel
theorem checked061 : line (-3) (-3) (-3) (-3) 9 = true := by decide +kernel
theorem checked087 : line (-3) (-3) 5 (-3) 1 = true := by decide +kernel
theorem checked125 : line (-3) (-3) 13 1 13 = true := by decide +kernel
theorem checked187 : line (-3) 1 5 (-3) 9 = true := by decide +kernel
theorem checked234 : line 1 (-3) (-11) 1 1 = true := by decide +kernel
theorem checked296 : line 1 (-3) 9 (-3) (-3) = true := by decide +kernel
theorem checked364 : line 1 1 1 (-3) (-11) = true := by decide +kernel
theorem checked020 : three 1 (-3) 13 = true := by decide +kernel

end Pivot.Scalar
