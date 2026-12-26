import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test150W0 : four (-3) 1 (-7) 1 1 (-11) = true := by decide +kernel
theorem test150W1 : four (-3) 1 (-7) 1 1 (-7) = true := by decide +kernel
theorem test150W2 : four (-3) 1 (-7) 1 1 (-3) = true := by decide +kernel
theorem test150W3 : four (-3) 1 (-7) 1 1 1 = true := by decide +kernel
theorem test150W4 : four (-3) 1 (-7) 1 1 5 = true := by decide +kernel
theorem test150W5 : four (-3) 1 (-7) 1 1 9 = true := by decide +kernel
theorem test150W6 : four (-3) 1 (-7) 1 1 13 = true := by decide +kernel
theorem checked150 : line (-3) 1 (-7) 1 1 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test150W0,test150W1,test150W2,test150W3,test150W4,test150W5,test150W6]
theorem test179W0 : four (-3) 1 1 1 5 (-11) = true := by decide +kernel
theorem test179W1 : four (-3) 1 1 1 5 (-7) = true := by decide +kernel
theorem test179W2 : four (-3) 1 1 1 5 (-3) = true := by decide +kernel
theorem test179W3 : four (-3) 1 1 1 5 1 = true := by decide +kernel
theorem test179W4 : four (-3) 1 1 1 5 5 = true := by decide +kernel
theorem test179W5 : four (-3) 1 1 1 5 9 = true := by decide +kernel
theorem test179W6 : four (-3) 1 1 1 5 13 = true := by decide +kernel
theorem checked179 : line (-3) 1 1 1 5 = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test179W0,test179W1,test179W2,test179W3,test179W4,test179W5,test179W6]
theorem test350W0 : four 1 1 (-3) (-3) (-11) (-11) = true := by decide +kernel
theorem test350W1 : four 1 1 (-3) (-3) (-11) (-7) = true := by decide +kernel
theorem test350W2 : four 1 1 (-3) (-3) (-11) (-3) = true := by decide +kernel
theorem test350W3 : four 1 1 (-3) (-3) (-11) 1 = true := by decide +kernel
theorem test350W4 : four 1 1 (-3) (-3) (-11) 5 = true := by decide +kernel
theorem test350W5 : four 1 1 (-3) (-3) (-11) 9 = true := by decide +kernel
theorem test350W6 : four 1 1 (-3) (-3) (-11) 13 = true := by decide +kernel
theorem checked350 : line 1 1 (-3) (-3) (-11) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test350W0,test350W1,test350W2,test350W3,test350W4,test350W5,test350W6]
theorem checked145 : line (-3) 1 (-7) (-3) 9 = true := by decide +kernel
theorem checked209 : line (-3) 1 9 1 13 = true := by decide +kernel
theorem checked258 : line 1 (-3) (-3) (-3) 13 = true := by decide +kernel
theorem checked314 : line 1 (-3) 13 (-3) 13 = true := by decide +kernel
theorem checked397 : line 1 1 9 (-3) 9 = true := by decide +kernel

end Pivot.Scalar
