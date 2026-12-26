import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test291W0 : four 1 (-3) 5 1 5 (-11) = true := by decide +kernel
theorem test291W1 : four 1 (-3) 5 1 5 (-7) = true := by decide +kernel
theorem test291W2 : four 1 (-3) 5 1 5 (-3) = true := by decide +kernel
theorem test291W3 : four 1 (-3) 5 1 5 1 = true := by decide +kernel
theorem test291W4 : four 1 (-3) 5 1 5 5 = true := by decide +kernel
theorem test291W5 : four 1 (-3) 5 1 5 9 = true := by decide +kernel
theorem test291W6 : four 1 (-3) 5 1 5 13 = true := by decide +kernel
theorem checked291 : line 1 (-3) 5 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test291W0,test291W1,test291W2,test291W3,test291W4,test291W5,test291W6]
theorem test190W0 : four (-3) 1 5 1 (-7) (-11) = true := by decide +kernel
theorem test190W1 : four (-3) 1 5 1 (-7) (-7) = true := by decide +kernel
theorem test190W2 : four (-3) 1 5 1 (-7) (-3) = true := by decide +kernel
theorem test190W3 : four (-3) 1 5 1 (-7) 1 = true := by decide +kernel
theorem test190W4 : four (-3) 1 5 1 (-7) 5 = true := by decide +kernel
theorem test190W5 : four (-3) 1 5 1 (-7) 9 = true := by decide +kernel
theorem test190W6 : four (-3) 1 5 1 (-7) 13 = true := by decide +kernel
theorem checked190 : line (-3) 1 5 1 (-7) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test190W0,test190W1,test190W2,test190W3,test190W4,test190W5,test190W6]
theorem checked007 : three (-3) 1 (-11) = true := by decide +kernel
theorem checked031 : line (-3) (-3) (-11) (-3) 1 = true := by decide +kernel
theorem checked041 : line (-3) (-3) (-11) 1 13 = true := by decide +kernel
theorem checked055 : line (-3) (-3) (-7) 1 13 = true := by decide +kernel
theorem checked077 : line (-3) (-3) 1 1 (-11) = true := by decide +kernel
theorem checked117 : line (-3) (-3) 13 (-3) 9 = true := by decide +kernel
theorem checked173 : line (-3) 1 1 (-3) 9 = true := by decide +kernel
theorem checked224 : line 1 (-3) (-11) (-3) (-11) = true := by decide +kernel
theorem checked283 : line 1 (-3) 5 (-3) 1 = true := by decide +kernel
theorem checked329 : line 1 1 (-11) 1 (-11) = true := by decide +kernel
theorem checked012 : three (-3) 1 9 = true := by decide +kernel

end Pivot.Scalar
