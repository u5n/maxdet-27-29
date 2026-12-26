import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test176W0 : four (-3) 1 1 1 (-7) (-11) = true := by decide +kernel
theorem test176W1 : four (-3) 1 1 1 (-7) (-7) = true := by decide +kernel
theorem test176W2 : four (-3) 1 1 1 (-7) (-3) = true := by decide +kernel
theorem test176W3 : four (-3) 1 1 1 (-7) 1 = true := by decide +kernel
theorem test176W4 : four (-3) 1 1 1 (-7) 5 = true := by decide +kernel
theorem test176W5 : four (-3) 1 1 1 (-7) 9 = true := by decide +kernel
theorem test176W6 : four (-3) 1 1 1 (-7) 13 = true := by decide +kernel
theorem checked176 : line (-3) 1 1 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test176W0,test176W1,test176W2,test176W3,test176W4,test176W5,test176W6]
theorem test192W0 : four (-3) 1 5 1 1 (-11) = true := by decide +kernel
theorem test192W1 : four (-3) 1 5 1 1 (-7) = true := by decide +kernel
theorem test192W2 : four (-3) 1 5 1 1 (-3) = true := by decide +kernel
theorem test192W3 : four (-3) 1 5 1 1 1 = true := by decide +kernel
theorem test192W4 : four (-3) 1 5 1 1 5 = true := by decide +kernel
theorem test192W5 : four (-3) 1 5 1 1 9 = true := by decide +kernel
theorem test192W6 : four (-3) 1 5 1 1 13 = true := by decide +kernel
theorem checked192 : line (-3) 1 5 1 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test192W0,test192W1,test192W2,test192W3,test192W4,test192W5,test192W6]
theorem test396W0 : four 1 1 9 (-3) 5 (-11) = true := by decide +kernel
theorem test396W1 : four 1 1 9 (-3) 5 (-7) = true := by decide +kernel
theorem test396W2 : four 1 1 9 (-3) 5 (-3) = true := by decide +kernel
theorem test396W3 : four 1 1 9 (-3) 5 1 = true := by decide +kernel
theorem test396W4 : four 1 1 9 (-3) 5 5 = true := by decide +kernel
theorem test396W5 : four 1 1 9 (-3) 5 9 = true := by decide +kernel
theorem test396W6 : four 1 1 9 (-3) 5 13 = true := by decide +kernel
theorem checked396 : line 1 1 9 (-3) 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test396W0,test396W1,test396W2,test396W3,test396W4,test396W5,test396W6]
theorem checked146 : line (-3) 1 (-7) (-3) 13 = true := by decide +kernel
theorem checked210 : line (-3) 1 13 (-3) (-11) = true := by decide +kernel
theorem checked259 : line 1 (-3) (-3) 1 (-11) = true := by decide +kernel
theorem checked315 : line 1 (-3) 13 1 (-11) = true := by decide +kernel
theorem checked398 : line 1 1 9 (-3) 13 = true := by decide +kernel

end Pivot.Scalar
