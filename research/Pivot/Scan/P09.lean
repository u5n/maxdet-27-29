import Pivot.Kernel
namespace Pivot.Scalar

set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

theorem test380W0 : four 1 1 5 (-3) (-3) (-11) = true := by decide +kernel
private theorem pool380W1 :
    pool ⟨1,1,1,1,1,1,5,-3,-3,-7⟩ false = [⟨1,-3,-3,-7⟩,⟨1,-3,1,1⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,1,-7⟩,⟨1,5,5,1⟩] := by decide +kernel
private theorem run380W1 :
    run 128 5 ⟨60,84,124,276,64,76,192,-160,-188,-288⟩ [⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,5,1,-7⟩,⟨-3,-3,-7,1⟩] [⟨1,-3,-3,-7⟩,⟨1,-3,1,1⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,1,-7⟩,⟨1,5,5,1⟩] = true := by decide +kernel
theorem test380W1 : four 1 1 5 (-3) (-3) (-7) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool380W1]
  exact run380W1

private theorem pool380W2 :
    pool ⟨1,1,1,1,1,1,5,-3,-3,-3⟩ false = [⟨1,-7,1,-3⟩,⟨1,-3,-3,5⟩,⟨1,-3,1,-3⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,1,-3⟩,⟨1,5,5,5⟩,⟨1,9,1,-3⟩] := by decide +kernel
private theorem run380W2 :
    run 128 5 ⟨60,84,84,236,64,64,180,-156,-168,-168⟩ [⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,5,1,-3⟩,⟨-3,-3,-3,1⟩] [⟨1,-7,1,-3⟩,⟨1,-3,-3,5⟩,⟨1,-3,1,-3⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,1,-3⟩,⟨1,5,5,5⟩,⟨1,9,1,-3⟩] = true := by decide +kernel
theorem test380W2 : four 1 1 5 (-3) (-3) (-3) = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool380W2]
  exact run380W2

private theorem pool380W3 :
    pool ⟨1,1,1,1,1,1,5,-3,-3,1⟩ false = [⟨1,-3,-3,1⟩,⟨1,-3,1,-7⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,1,1⟩,⟨1,5,5,-7⟩] := by decide +kernel
private theorem run380W3 :
    run 128 5 ⟨60,84,76,228,64,52,168,-152,-148,-48⟩ [⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,5,1,1⟩,⟨-3,-3,1,1⟩] [⟨1,-3,-3,1⟩,⟨1,-3,1,-7⟩,⟨1,1,-7,-3⟩,⟨1,1,-3,-3⟩,⟨1,1,1,-3⟩,⟨1,1,5,-3⟩,⟨1,1,9,-3⟩,⟨1,5,1,1⟩,⟨1,5,5,-7⟩] = true := by decide +kernel
theorem test380W3 : four 1 1 5 (-3) (-3) 1 = true := by
  unfold four test
  apply Bool.or_eq_true_iff.mpr
  right
  rw [pool380W3]
  exact run380W3

theorem test380W4 : four 1 1 5 (-3) (-3) 5 = true := by decide +kernel
theorem test380W5 : four 1 1 5 (-3) (-3) 9 = true := by decide +kernel
theorem test380W6 : four 1 1 5 (-3) (-3) 13 = true := by decide +kernel
theorem checked380 : line 1 1 5 (-3) (-3) = true := by
  simp only [line,alphabet,List.all_cons,List.all_nil,Bool.and_self,
    test380W0,test380W1,test380W2,test380W3,test380W4,test380W5,test380W6]

end Pivot.Scalar
