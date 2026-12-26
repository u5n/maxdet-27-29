import Global27.Triangular
import Global27.Primes
import Global27.Certificate
import Order27.Integral

/-! # Short witnesses of a local obstruction on a whole square

The input need not have a certified determinant, spectrum, or positivity
proof. A successful witness excludes every integral Gram factorization.
-/
namespace Global27.Packed.Tile
open Exact Matrix
open Order27 (liftQ RationalGram)

def sumMark (t : Tile) (C : Witt) : ℕ → Fin 4
  | 0 => 0
  | n+1 => sumMark t C n + C.eval (t.diag n).natAbs

def blocks (t : Tile) (C : Witt) := t.sound && t.sumMark C 27 != 0

variable {t : Tile} {C : Witt}

theorem marks (t : Tile) (C : Witt) (n : ℕ) :
    t.sumMark C n = ∑ i : Fin n, C.eval (t.diag i).natAbs := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C.eval (t.diag i).natAbs)]
  induction n with
  | zero => simp [sumMark]
  | succ n ih => rw [sumMark,ih,Finset.sum_range_succ]

theorem lift_prod (A B : Sq 27) : liftQ (A*B) = liftQ A * liftQ B := by
  ext i j
  simp only [Order27.liftQ_apply,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]

theorem lifted (h : t.sound = true) (sym : t.Gᵀ = t.G) :
    liftQ t.T * liftQ t.G * (liftQ t.T)ᵀ =
      Matrix.diagonal (fun i : Fin 27 => (t.diag i:ℚ)) := by
  change liftQ t.T * liftQ t.G * liftQ t.Tᵀ = _
  rw [←lift_prod,←lift_prod,finish h sym]
  ext i j
  simp [Matrix.diagonal_apply]

theorem certificate (h : t.sound = true) (sym : t.Gᵀ = t.G) (C : Witt) :
    C.Certificate (liftQ t.G) (t.sumMark C 27) := by
  refine ⟨liftQ t.T,(fun i => (t.diag i:ℚ)),?_,lifted h sym,?_⟩
  · intro i
    change (0 : ℚ) < (t.diag i:ℚ)
    exact_mod_cast ((properties h).2 i i.isLt).2
  rw [marks]
  refine Finset.sum_congr rfl fun i _ => ?_
  have positive := ((properties h).2 i i.isLt).2
  have eq : (t.diag i:ℚ)*((1:ℕ):ℚ) = (t.diag i).natAbs := by
    rw [←Int.cast_natCast (t.diag i).natAbs,Int.natCast_natAbs,abs_of_pos positive]
    simp
  rw [C.mark_repr (Int.natAbs_pos.mpr positive.ne') (by decide : 0 < 1) eq,mul_one]

theorem reject (block : t.blocks C = true) :
    ¬∃ A : Sq 27, t.G = gram A := by
  simp only [blocks,Bool.and_eq_true,bne_iff_ne] at block
  rintro ⟨A,h⟩
  have sym : t.Gᵀ = t.G := by rw [h];simp [gram,transpose_mul]
  have yes : RationalGram (liftQ t.G) := by
    refine ⟨liftQ A,?_⟩
    rw [h,gram,lift_prod]
    rfl
  exact block.2 ((certificate block.1 sym C).zero yes)

end Global27.Packed.Tile
