import Order27.ThreeRat

/-! # Local invariants, with arbitrary square classes

A function on positive integers with these three properties extends
to positive rationals and detects a necessary condition on any rational
Gram decomposition. The proofs of the arithmetic identities use a
common denominator. This simultaneously handles the odd primes and 2.
-/
namespace Global27

structure Witt where
  eval : ℕ → Fin 4
  one : eval 1 = 0
  scale : ∀ {m n}, 0 < m → 0 < n → eval (m*n^2) = eval m
  move : ∀ {m n}, 0 < m → 0 < n →
    eval m + eval n = eval (m+n) + eval (m*n*(m+n))

namespace Witt
open Order27.Three (repr_pos num_pos)
variable (C : Witt) {x y : ℚ} {n d : ℕ}

def mark (x : ℚ) := C.eval (x.num.natAbs*x.den)

theorem mark_repr (hn : 0 < n) (hd : 0 < d) (eq : x * d = n) :
    C.mark x = C.eval (n*d) := by
  have hx : 0 < x := pos_of_mul_pos_left
    (eq.trans_gt (show (0:ℚ) < n by exact_mod_cast hn)) (Nat.cast_nonneg d)
  have mul : x.num.natAbs * d = n * x.den := by
    suffices (x.num.natAbs:ℚ) * d = (n:ℚ) * x.den by exact_mod_cast this
    rw [← repr_pos hx, ← eq]
    ring
  have scale : x.num.natAbs * x.den * d^2 = n*d*x.den^2 := by
    calc
      _ = x.num.natAbs * d * (d*x.den) := by ring
      _ = _ := by rw [mul]; ring
  rw [mark, ← C.scale (Nat.mul_pos (num_pos hx) x.den_pos) hd,
    scale, C.scale (Nat.mul_pos hn hd) x.den_pos]

theorem mul_sq (hx : 0 < x) (hy : y ≠ 0) : C.mark (x*y^2) = C.mark x := by
  rw [← sq_abs]
  have h := abs_pos.mpr hy
  let v := |y|
  let n := x.num.natAbs*v.num.natAbs^2
  let d := x.den*v.den^2
  have eq : x*v^2*d = n := by
    unfold n d
    push_cast
    rw [←repr_pos hx,←repr_pos h]
    ring
  have pn := num_pos hx
  have pv : 0 < v.num.natAbs := num_pos h
  rw [C.mark_repr (by unfold n; positivity) (by unfold d; positivity) eq,mark]
  have k : n*d = x.num.natAbs*x.den*(v.num.natAbs*v.den)^2 := by unfold n d; ring
  rw [k,C.scale (Nat.mul_pos pn x.den_pos) (Nat.mul_pos pv v.den_pos)]

theorem binary (hx : 0 < x) (hy : 0 < y) :
    C.mark x + C.mark y = C.mark (x+y) + C.mark (x*y*(x+y)) := by
  let D := x.den*y.den
  let A := x.num.natAbs*y.den
  let B := y.num.natAbs*x.den
  have d : 0 < D := Nat.mul_pos x.den_pos y.den_pos
  have a : 0 < A := Nat.mul_pos (num_pos hx) y.den_pos
  have b : 0 < B := Nat.mul_pos (num_pos hy) x.den_pos
  have ex : x * D = A := by
    unfold D A
    push_cast
    rw [← repr_pos hx,mul_assoc]
  have ey : y * D = B := by
    unfold D B
    push_cast
    rw [← repr_pos hy]
    ring
  have ez : (x+y) * D = ((A+B : ℕ) : ℚ) := by rw [add_mul,ex,ey,Nat.cast_add]
  have et : x*y*(x+y)*(D^3:ℕ) = ((A*B*(A+B):ℕ):ℚ) := by
    rw [Nat.cast_pow,Nat.cast_mul (A*B) (A+B),Nat.cast_mul A B,←ez,←ex,←ey]
    ring
  rw [C.mark_repr a d ex,C.mark_repr b d ey,C.mark_repr (add_pos a b) d ez,
    C.mark_repr (by positivity) (by positivity) et,
    C.move (Nat.mul_pos a d) (Nat.mul_pos b d),add_mul]
  congr 2
  ring

theorem mark_one : C.mark 1 = 0 := by simpa [mark] using C.one

end Witt
end Global27
