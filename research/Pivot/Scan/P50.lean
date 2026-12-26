import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test404W0 : four 1 1 9 1 9 (-11) = true := by decide +kernel
theorem test404W1 : four 1 1 9 1 9 (-7) = true := by decide +kernel
theorem test404W2 : four 1 1 9 1 9 (-3) = true := by decide +kernel
theorem test404W3 : four 1 1 9 1 9 1 = true := by decide +kernel
theorem test404W4 : four 1 1 9 1 9 5 = true := by decide +kernel
theorem test404W5 : four 1 1 9 1 9 9 = true := by decide +kernel
theorem test404W6 : four 1 1 9 1 9 13 = true := by decide +kernel
theorem checked404 : line 1 1 9 1 9 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test404W0,test404W1,test404W2,test404W3,test404W4,test404W5,test404W6]
theorem test331W0 : four 1 1 (-11) 1 (-3) (-11) = true := by decide +kernel
theorem test331W1 : four 1 1 (-11) 1 (-3) (-7) = true := by decide +kernel
theorem test331W2 : four 1 1 (-11) 1 (-3) (-3) = true := by decide +kernel
theorem test331W3 : four 1 1 (-11) 1 (-3) 1 = true := by decide +kernel
theorem test331W4 : four 1 1 (-11) 1 (-3) 5 = true := by decide +kernel
theorem test331W5 : four 1 1 (-11) 1 (-3) 9 = true := by decide +kernel
theorem test331W6 : four 1 1 (-11) 1 (-3) 13 = true := by decide +kernel
theorem checked331 : line 1 1 (-11) 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test331W0,test331W1,test331W2,test331W3,test331W4,test331W5,test331W6]
theorem test292W0 : four 1 (-3) 5 1 9 (-11) = true := by decide +kernel
theorem test292W1 : four 1 (-3) 5 1 9 (-7) = true := by decide +kernel
theorem test292W2 : four 1 (-3) 5 1 9 (-3) = true := by decide +kernel
theorem test292W3 : four 1 (-3) 5 1 9 1 = true := by decide +kernel
theorem test292W4 : four 1 (-3) 5 1 9 5 = true := by decide +kernel
theorem test292W5 : four 1 (-3) 5 1 9 9 = true := by decide +kernel
theorem test292W6 : four 1 (-3) 5 1 9 13 = true := by decide +kernel
theorem checked292 : line 1 (-3) 5 1 9 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test292W0,test292W1,test292W2,test292W3,test292W4,test292W5,test292W6]
theorem checked134 : line (-3) 1 (-11) 1 (-7) = true := by decide +kernel
theorem checked200 : line (-3) 1 9 (-3) 5 = true := by decide +kernel
theorem checked244 : line 1 (-3) (-7) (-3) 13 = true := by decide +kernel
theorem checked305 : line 1 (-3) 9 1 5 = true := by decide +kernel
theorem checked373 : line 1 1 1 1 (-3) = true := by decide +kernel

end Pivot.Scalar
