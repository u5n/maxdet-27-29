import Order27.Gains

/-! # Matrix-level bounds for a large 27 by 27 relaxation

The mixed-form estimate is proved by subtracting (x+y)(x+y)ᵀ/2 from
the 25 by 25 core. Its new diagonal is at most 25. If the inverse
form were too small, this downdate would retain too much determinant.
-/
namespace Order27
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {G B : Mat ι} {x y : ι → ℚ} {z : ℚ}

def level (G : Mat ι) := G.det / ((4:ℚ)^24 * V)

theorem scale_pos : 0 < (4:ℚ)^24 * V := by norm_num [V]

theorem level_pos (p : G.PosDef) : 0 < level G := div_pos p.det_pos scale_pos

theorem level_pair (p : B.PosDef) (x y : ι → ℚ) (z : ℚ) :
    level (pair B x y 27 z) = level B * score 27 (q B x x) (q B y y) (q B x y) z := by
  rw [level,level,pair_det p]
  ring

theorem level_low_iff : low ≤ level G ↔ (4:ℚ)^26 * R^2 ≤ G.det := by
  rw [level,le_div_iff₀ scale_pos]
  norm_num [low,V,R]

structure High (G : Mat ι) : Prop extends Relax 27 G where
  size : Fintype.card ι = 27
  large : low ≤ level G

theorem High.raw (h : High G) : (4:ℚ)^26 * R^2 ≤ G.det :=
  level_low_iff.mp h.large

theorem High.upper (h : High G) : level G ≤ top := by
  rw [level,div_le_iff₀ scale_pos]
  apply (h.toRelax.upper27 h.size).trans
  norm_num [U,V,top]

theorem level_reindex (G : Mat ι) (e : κ ≃ ι) :
    level (G.submatrix e e) = level G := by
  rw [level,level,det_submatrix_equiv_self]

theorem High.reindex (h : High G) (e : κ ≃ ι) : High (G.submatrix e e) :=
  ⟨h.toRelax.restrict e.injective,(Fintype.card_congr e).trans h.size,
    by rw [level_reindex]; exact h.large⟩

theorem High.pair_view (h : High G) {i j : ι} (ne : i ≠ j) :
    High (pair (core G i j) (profile G i j i) (profile G i j j) 27 (G i j)) := by
  have a := h.reindex (twoEquiv ne)
  rw [two_block h.pd ne (h.diag i) (h.diag j)] at a
  exact a

theorem high_size (h : High (pair B x y 27 z)) : Fintype.card ι = 25 := by
  have s := h.size
  rw [Fintype.card_sum,Fintype.card_fin] at s
  omega

theorem core_level (r : Relax 27 B) (h : High (pair B x y 27 z)) : level B ≤ 1 := by
  rw [level,div_le_iff₀ scale_pos,one_mul]
  exact r.upper25 (high_size h)

theorem high_frame (r : Relax 27 B) (h : High (pair B x y 27 z)) :
    Frame (q B x x) (q B y y) (q B x y) z := by
  obtain ⟨a,c,pos⟩ := pair_data r.pd h.pd
  refine ⟨q_nn r.pd x,q_nn r.pd y,a,c,q_abs r.pd x y,?_⟩
  have le := h.large
  rw [level_pair r.pd] at le
  exact le.trans (mul_le_of_le_one_left pos.le (core_level r h))

omit [Fintype ι] [DecidableEq ι] in
theorem residue_square {a b : ℚ} (ha : Residue a) (hb : Residue b) : 4 ≤ (a+b)^2 := by
  obtain ⟨i,rfl,hi⟩ := ha
  obtain ⟨j,rfl,hj⟩ := hb
  rcases show i+j ≤ -2 ∨ 2 ≤ i+j by omega with e|e
  · have l : (i:ℚ)+j ≤ -2 := by exact_mod_cast e
    nlinarith only [l]
  · have l : (2:ℚ) ≤ i+j := by exact_mod_cast e
    nlinarith only [l]

theorem mixed_lower (r : Relax 27 B) (h : High (pair B x y 27 z))
    (hx : ∀ k, Residue (x k)) (hy : ∀ k, Residue (y k)) :
    63/100 < (q B x x + q B y y)/2 + q B x y := by
  have bound := (high_frame r h).upper
  have raw := h.raw
  rw [pair_det r.pd] at raw
  have base := raw.trans (mul_le_mul_of_nonneg_left bound r.pd.det_pos.le)
  have large : (25:ℚ)^Fintype.card ι < B.det * (1 - 63/100) := by
    rw [high_size h]
    norm_num [R] at base ⊢
    linarith only [base]
  have small (k) : B k k - (1/2:ℚ) * ((x+y) k)^2 ≤ 25 := by
    rw [r.diag,Pi.add_apply]
    norm_num
    linarith only [residue_square (hx k) (hy k)]
  have improve := shift_obstruction r.pd (x+y) (by norm_num) (by norm_num) (by norm_num)
    small large
  rw [q_add r.pd] at improve
  linarith only [improve]

end Order27
