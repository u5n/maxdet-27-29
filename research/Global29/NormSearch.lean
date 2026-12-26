import Exact.Basics
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Sqrt

/-!
# Checking norms in an arithmetic progression

When a complementary determinant has square class p, and the off-diagonal
entry b is known modulo m, only the interval |b| ≤ (x+y)/2 need be tested.
The bit masks contain the square residues modulo 240 and modulo 143. They
only accelerate rejection. Surviving values are checked with Nat.sqrt.
-/
namespace Global29.Complement

def maskA : ℕ := 53919896648612529118792746221866451010054217136318037193303947018771
def maskB : ℕ := 12337925766874303876000583143494390993435

def testSquare (n : ℕ) : Bool :=
  maskA.testBit (n % 240) &&
  maskB.testBit (n % 143) &&
  (n.sqrt * n.sqrt == n)

private theorem mask {N A : ℕ} (hn : 0 < N)
    (h : ∀ i : Fin N, A.testBit ((i.val*i.val)%N) = true) (n : ℕ) :
    A.testBit ((n*n)%N) = true := by
  rw [Nat.mul_mod]
  exact h ⟨n%N,Nat.mod_lt _ hn⟩

set_option maxRecDepth 8000 in
private theorem passA : ∀ i : Fin 240, maskA.testBit ((i.val*i.val)%240) = true :=
  by decide +kernel

set_option maxRecDepth 8000 in
private theorem passB : ∀ i : Fin 143, maskB.testBit ((i.val*i.val)%143) = true :=
  by decide +kernel

theorem test_square (v : ℤ) : testSquare (v^2).toNat = true := by
  have e : (v^2).toNat = v.natAbs * v.natAbs := by
    rw [← Int.natAbs_mul,← sq]
    exact Int.ofNat_injective ((Int.toNat_of_nonneg (sq_nonneg v)).trans
      (Int.natAbs_of_nonneg (sq_nonneg v)).symm)
  rw [e,testSquare,mask (by decide) passA,mask (by decide) passB,Nat.sqrt_eq]
  simp

def tryValue (x y p b : ℤ) : Bool :=
  let n := x*y-b*b
  decide (0 ≤ n) && testSquare (n/p).toNat

def normTest (x y p m r : ℤ) : Bool :=
  let a := (x+y)/2
  let off := (r+a)%m-a
  (List.range (((x+y)/m).toNat+1)).any (fun k => tryValue x y p (off+m*k))

theorem norm_test {x y p m r b v : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p)
    (hm : 0 < m) (res : m ∣ b - r) (sqv : x*y-b^2 = p*v^2) :
    normTest x y p m r = true := by
  have nn := mul_nonneg hp.le (sq_nonneg v)
  have lo : -(x+y) ≤ 2*b := by
    by_contra! h
    have hsq := sq_lt_sq' (by omega : -( -2*b) < x+y) (by omega : x+y < -2*b)
    nlinarith [sq_nonneg (x-y)]
  have hi : 2*b ≤ x+y := by
    by_contra! h
    have hsq := sq_lt_sq' (by omega : -(2*b) < x+y) h
    nlinarith [sq_nonneg (x-y)]
  let a := (x+y)/2
  have low : 0 ≤ b+a := by unfold a;omega
  have high : b+a ≤ x+y := by unfold a;omega
  have lt := Int.ediv_le_ediv hm high
  have dz := Int.ediv_nonneg low hm.le
  have eq : (r+a)%m = (b+a)%m := (Int.modEq_iff_dvd.mpr res).add (Int.ModEq.refl a)
  apply List.any_eq_true.mpr
  refine ⟨((b+a)/m).toNat,List.mem_range.mpr (by omega),?_⟩
  change tryValue x y p ((r+a)%m-a+m*↑((b+a)/m).toNat) = true
  have off : (r+a)%m-a+m*↑((b+a)/m).toNat = b := by
    rw [Int.toNat_of_nonneg dz,eq]
    linarith [Int.emod_add_mul_ediv (b+a) m]
  rw [off,tryValue]
  rw [← sq,sqv,Int.mul_ediv_cancel_left _ hp.ne',decide_eq_true nn,test_square]
  rfl
end Global29.Complement
