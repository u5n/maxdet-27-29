import Order27.ThreeNat
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.FieldSimp

/-! # A binary relation over the positive rationals

Changing a positive one-dimensional coefficient by a nonzero square
does not affect its residue. Orthogonalizing two coordinates likewise
preserves the sum of residues. All proofs use integer arithmetic.
-/
namespace Order27.Three

def tagQ (x : ℚ) : Code := tag (x.num.natAbs * x.den)
def mark (x : ℚ) : Fin 4 := sig (tagQ x)

variable {x y : ℚ} {n d : ℕ}

theorem repr_pos (hx : 0 < x) : x * x.den = (x.num.natAbs : ℚ) := by
  rw [Rat.mul_den_eq_num]
  rw [← Int.cast_natCast (R:=ℚ), Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx.le)]

theorem num_pos (hx : 0 < x) : 0 < x.num.natAbs := by
  have := Rat.num_pos.mpr hx
  omega

theorem tag_repr (hn : 0 < n) (hd : 0 < d) (eq : x * d = n) :
    tagQ x = tag (n*d) := by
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
  rw [tagQ, ← tag_mul_square (Nat.mul_pos (num_pos hx) x.den_pos) hd,
    scale, tag_mul_square (Nat.mul_pos hn hd) x.den_pos]

theorem mark_repr (hn : 0 < n) (hd : 0 < d) (eq : x * d = n) :
    mark x = sig (tag (n*d)) := congrArg sig (tag_repr hn hd eq)

theorem tagQ_mul (hx : 0 < x) (hy : 0 < y) :
    tagQ (x*y) = mix (tagQ x) (tagQ y) := by
  have eq : x*y*(x.den*y.den : ℕ) = ((x.num.natAbs*y.num.natAbs : ℕ) : ℚ) := by
    push_cast
    rw [← repr_pos hx,← repr_pos hy]
    ring
  rw [tag_repr (Nat.mul_pos (num_pos hx) (num_pos hy)) (Nat.mul_pos x.den_pos y.den_pos) eq,
    mul_mul_mul_comm, tag_mul (Nat.mul_pos (num_pos hx) x.den_pos)
      (Nat.mul_pos (num_pos hy) y.den_pos)]
  rfl

theorem tagQ_sq (hx : x ≠ 0) : tagQ (x^2) = (false,false) := by
  rw [← sq_abs, sq, tagQ_mul (abs_pos.mpr hx) (abs_pos.mpr hx)]
  simp [mix]

theorem mul_sq (hx : 0 < x) (hy : y ≠ 0) : mark (x*y^2) = mark x := by
  rw [mark,tagQ_mul hx (sq_pos_of_ne_zero hy),tagQ_sq hy]
  simp [mark,mix]

theorem binary (hx : 0 < x) (hy : 0 < y) :
    mark x + mark y = mark (x+y) + mark (x*y*(x+y)) := by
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
  unfold mark
  rw [tagQ_mul (mul_pos hx hy) (add_pos hx hy),tagQ_mul hx hy,tag_repr a d ex,tag_repr b d ey,
    tag_repr (add_pos a b) d ez,add_mul]
  exact relation _ _ (Nat.mul_pos a d) (Nat.mul_pos b d)

theorem mark_one : mark 1 = 0 := by decide +kernel

end Order27.Three
