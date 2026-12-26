import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test177W0 : four (-3) 1 1 1 (-3) (-11) = true := by decide +kernel
theorem test177W1 : four (-3) 1 1 1 (-3) (-7) = true := by decide +kernel
private theorem pool177W2 :
    pool ⟨1,1,1,1,-3,1,1,1,-3,-3⟩ false = [⟨-3,5,1,1⟩,⟨1,-7,1,5⟩,⟨1,-7,5,-3⟩,⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,1⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,1,-3,5⟩,⟨1,1,1,-3⟩,⟨1,5,1,-7⟩] := by decide +kernel
private theorem run177W2 :
    run 128 5 ⟨60,228,60,68,-152,44,-24,56,-156,-72⟩ [⟨1,-3,1,1⟩,⟨-3,1,1,-3⟩,⟨1,1,1,-3⟩,⟨1,-3,-3,1⟩] [⟨-3,5,1,1⟩,⟨1,-7,1,5⟩,⟨1,-7,5,-3⟩,⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,1⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,1,-3,5⟩,⟨1,1,1,-3⟩,⟨1,5,1,-7⟩] = true := by decide +kernel
theorem test177W2 : four (-3) 1 1 1 (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool177W2]
  exact run177W2

theorem test177W3 : four (-3) 1 1 1 (-3) 1 = true := by decide +kernel
private theorem pool177W4 :
    pool ⟨1,1,1,1,-3,1,1,1,-3,5⟩ false = [⟨1,-7,1,-3⟩,⟨1,-7,5,5⟩,⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,1⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,1,-3,-3⟩,⟨1,1,1,5⟩] := by decide +kernel
private theorem run177W4 :
    run 128 5 ⟨60,228,76,84,-152,52,-48,64,-148,168⟩ [⟨1,-3,1,1⟩,⟨-3,1,1,-3⟩,⟨1,1,1,5⟩,⟨1,-3,5,1⟩] [⟨1,-7,1,-3⟩,⟨1,-7,5,5⟩,⟨1,-3,-7,1⟩,⟨1,-3,-3,1⟩,⟨1,-3,1,1⟩,⟨1,-3,5,1⟩,⟨1,-3,9,1⟩,⟨1,1,-3,-3⟩,⟨1,1,1,5⟩] = true := by decide +kernel
theorem test177W4 : four (-3) 1 1 1 (-3) 5 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool177W4]
  exact run177W4

theorem test177W5 : four (-3) 1 1 1 (-3) 9 = true := by decide +kernel
theorem test177W6 : four (-3) 1 1 1 (-3) 13 = true := by decide +kernel
theorem checked177 : line (-3) 1 1 1 (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test177W0,test177W1,test177W2,test177W3,test177W4,test177W5,test177W6]
theorem checked066 : line (-3) (-3) (-3) 1 1 = true := by decide +kernel
theorem checked100 : line (-3) (-3) 9 (-3) (-3) = true := by decide +kernel
theorem checked140 : line (-3) 1 (-7) (-3) (-11) = true := by decide +kernel
theorem checked204 : line (-3) 1 9 1 (-7) = true := by decide +kernel
theorem checked252 : line 1 (-3) (-3) (-3) (-11) = true := by decide +kernel
theorem checked309 : line 1 (-3) 13 (-3) (-7) = true := by decide +kernel
theorem checked377 : line 1 1 1 1 13 = true := by decide +kernel

end Pivot.Scalar
