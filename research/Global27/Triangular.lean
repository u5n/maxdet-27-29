import Global27.Tile

/-! # Two triangular tests by digit masks -/
namespace Global27.Packed.Tile
open Matrix Exact

def below (t : Tile) (i : ℕ) :=
  stride t.w 1 (26-i) (t.big >>> (t.w*(i*27))) t.center

def above (t : Tile) (i : ℕ) :=
  stride t.w 27 (26-i) (t.product i >>> (t.w*((i+1)*27+26))) (bias t.w)

def diag (t : Tile) (i : ℕ) := t.val i i * t.digit (i*27+(26-i))

def test (t : Tile) (i : ℕ) :=
  t.below i && t.above i && decide (0 < t.diag i)

def sound (t : Tile) := t.fits && (List.range 27).all t.test

variable {t : Tile} {i j : Fin 27}

theorem properties (h : t.sound = true) :
    t.fits = true ∧ ∀ i < 27, (t.below i = true ∧ t.above i = true) ∧ 0 < t.diag i := by
  simpa only [sound,test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
    using h

theorem triangular (h : t.sound = true) (lt : i < j) : t.T i j = 0 := by
  have v := ((properties h).2 i i.isLt).1.1
  have lim : t.center < 2^t.w := by have := t.space;omega
  have q := stride_spec t.width (by decide : 0 < 1) lim v (i:=26-j.val) (by omega)
  rw [Nat.mul_one,shift] at q
  change t.digit _ = _
  rw [digit,q,sub_self]

theorem upper (h : t.sound = true) (lt : i < j) : (t.T * t.Gᵀ) j i = 0 := by
  have v := ((properties h).2 i i.isLt).1.2
  have lim : bias t.w < 2^t.w := by have eq := twice t.width;have := Nat.two_pow_pos t.w;omega
  have q := stride_spec t.width (by decide : 0 < 27) lim v (i:=j.val-(i.val+1)) (by omega)
  rw [shift,show (i.val+1)*27+26+(j.val-(i.val+1))*27=j.val*27+26 by omega] at q
  rw [←dot (properties h).1,val,balanced,q,sub_self]

theorem finish (h : t.sound = true) (sym : t.Gᵀ = t.G) :
    t.T * t.G * t.Tᵀ = Matrix.diagonal (fun i : Fin 27 => t.diag i) := by
  let A := t.T * t.Gᵀ
  have m : A * t.Tᵀ = t.T * t.G * t.Tᵀ := by unfold A;rw [sym]
  have sy : (A * t.Tᵀ)ᵀ = A * t.Tᵀ := by
    rw [m,transpose_mul,transpose_mul,transpose_transpose,sym,Matrix.mul_assoc]
  have vanish (i j : Fin 27) (lt : i < j) : (A * t.Tᵀ) j i = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [Matrix.transpose_apply]
    rcases lt_or_ge k j with e|e
    · exact mul_eq_zero_of_left (upper h e) _
    exact mul_eq_zero_of_right _ (triangular h (lt.trans_le e))
  rw [←m]
  ext i j
  rcases lt_trichotomy i j with e|rfl|e
  · rw [diagonal_apply_ne _ e.ne,←sy,transpose_apply,vanish _ _ e]
  · rw [Matrix.mul_apply,diagonal_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [ite_eq_left rfl,diag,transpose_apply,dot (properties h).1]
      rfl
    intro k _ ne
    rw [Matrix.transpose_apply]
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact mul_eq_zero_of_left (upper h lt) _
    exact mul_eq_zero_of_right _ (triangular h gt)
  rw [diagonal_apply_ne _ e.ne',vanish _ _ e]

end Global27.Packed.Tile
