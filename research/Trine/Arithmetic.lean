/-!
# The integral rank-three calculation

Parameters d, a, b, s and t encode the moments of three integer
vectors. The guards are inequalities proved separately for an actual
matrix. The only final alternatives are the four exact square values.
-/
namespace Trine.Scalar

def energy (d a b s t : Int) := 2*a*b+s*t+29*d+6*d*d

def volume (d a b s t : Int) :=
  (57+8*d)*((7-d)*(7-d)-a*b)+s*s*b+t*t*a-(14-2*d)*s*t

def target (v : Int) := v = 2025 ∨ v = 2116 ∨ v = 2209 ∨ v = 2304

instance (v : Int) : Decidable (target v) := by unfold target;infer_instance

def ends (d a b s t : Int) :=
  decide (62 < energy d a b s t ∨ 2*energy d a b s t < 29*d ∨
    2*(a+b)+29+13*d < 3*(s+t) ∨ 2*(a+b)+29+13*d < 3*(s-t)) ||
  !decide (target (volume d a b s t))

def tail (d a b s : Int) := decide (a+2*d < s ∨ 62 < energy d a b s (-(b+2*d))) ||
  (List.range ((2*(b+2*d)).toNat+1)).all (fun u => ends d a b s (u-(b+2*d)))

def beginRow (d a b : Int) := decide (b < a ∨ 62 < energy d a b (a+2*d) (-(b+2*d))) ||
  (List.range 14).all (fun s => tail d a b s)

def row (d a : Int) := (List.range 32).all (fun b => beginRow d a b)

def run (d : Int) := [4,5,6,7].all (row d)

set_option maxHeartbeats 10000000
set_option maxRecDepth 4000

theorem r04 : row 0 4 = true := by decide +kernel
theorem r05 : row 0 5 = true := by decide +kernel
theorem r06 : row 0 6 = true := by decide +kernel
theorem r07 : row 0 7 = true := by decide +kernel
theorem zero : run 0 = true := by
  simp only [run,List.all_cons,List.all_nil,r04,r05,r06,r07,Bool.and_self]

theorem r14 : row 1 4 = true := by decide +kernel
theorem r15 : row 1 5 = true := by decide +kernel
theorem r16 : row 1 6 = true := by decide +kernel
theorem r17 : row 1 7 = true := by decide +kernel
theorem one : run 1 = true := by
  simp only [run,List.all_cons,List.all_nil,r14,r15,r16,r17,Bool.and_self]

theorem r24 : row 2 4 = true := by decide +kernel
theorem r25 : row 2 5 = true := by decide +kernel
theorem r26 : row 2 6 = true := by decide +kernel
theorem r27 : row 2 7 = true := by decide +kernel
theorem two : run 2 = true := by
  simp only [run,List.all_cons,List.all_nil,r24,r25,r26,r27,Bool.and_self]

end Trine.Scalar
