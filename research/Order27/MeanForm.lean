import Order27.ExtensionDet
import Order27.Gains

/-! # Constraining an ordinary pair over a clustered core

Write W = w/p and D = 4−W for the block statistics. The half-sum
of two ordinary columns has absolute value at least one everywhere.
A blockwise Cauchy estimate bounds its inverse quadratic form, including
the rank-one correction. For each individual column we retain the
positive penalty for splitting a block.
-/
namespace Order27.Forced
open Matrix Exact.Blocks
open Extensions (Ordinary head tail)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r p w : ℕ} {L : List ℕ}

def avg (x y : ι → ℚ) := (1/2:ℚ) • (x+y)

theorem avg_form (G : Mat ι) (g : G.PosDef) (x y : ι → ℚ) :
    q G (avg x y) (avg x y) = (q G x x + q G y y + 2*q G x y)/4 := by
  have a := q_add g x y
  unfold avg q at *
  rw [mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  linarith only [a]

theorem avg_linear (G : Mat ι) (x y : ι → ℚ) :
    q G 1 (avg x y) = (q G 1 x + q G 1 y)/2 := by
  unfold q avg
  rw [mulVec_smul,mulVec_add,dotProduct_smul,dotProduct_add,smul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem avg_entries {x y : ι → ℚ} (hx : Ordinary x) (hy : Ordinary y) (i : ι) :
    1 ≤ avg x y i * avg x y i := by
  rcases hx i with a|a <;> rcases hy i with b|b <;> norm_num [avg,a,b]

theorem dense_min (x : Fin r → ℚ) (hx : ∀ i, 1 ≤ x i * x i) :
    q (dense 6 (Fin r)) 1 1 ≤ q (dense 6 (Fin r)) x x := by
  have norm : (r:ℚ) ≤ x ⬝ᵥ x := by
    simpa only [dotProduct,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hx i)
  have cs := (PosDef.one : (1 : Mat (Fin r)).PosDef).star_dotProduct_mulVec_mul_le 1 x
  simp only [star_trivial, one_mulVec, one_dotProduct, dotProduct_one, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at cs
  have a := q_dense x x
  have b := q_dense_one (1 : Fin r → ℚ)
  simp only [Fintype.card_fin, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at a b
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < 6+r by positivity)
  linarith only [a,b,cs,norm]

theorem packed_min (x : Fin L.sum → ℚ) (hx : ∀ i, 1 ≤ x i * x i) :
    q (packed 6 L) 1 1 ≤ q (packed 6 L) x x := by
  induction L with
  | nil =>
    have h : x = 1 := funext (fun i => Fin.elim0 i)
    rw [h]
  | cons r L ih =>
    rw [Extensions.q_cons,Extensions.q_cons]
    exact add_le_add (dense_min (head r L x) (fun i => hx _))
      (ih (tail r L x) (fun i => hx _))

def W (L : List ℕ) : ℚ := partSum 6 L / (prodPart 6 L : ℚ)
def D (L : List ℕ) : ℚ := 4 - W L
def massOf (L : List ℕ) (x : Fin L.sum → ℚ) :=
  (Extensions.occupancy (prodPart 6 L) L (Extensions.digits L x):ℚ) / prodPart 6 L
def extra (L : List ℕ) (x : Fin L.sum → ℚ) :=
  (Extensions.energy (prodPart 6 L) L (Extensions.digits L x):ℚ) / prodPart 6 L -
    48*massOf L x

theorem pp (L : List ℕ) : (0:ℚ) < prodPart 6 L := by
  exact_mod_cast prod_pos (h:=6) (by decide) L

structure Core (L : List ℕ) : Prop where
  valid : fits L.sum L = true
  small : L.sum ≤ 27

namespace Core
variable {x y : Fin L.sum → ℚ} (c : Core L)
include c

theorem pd : (model 6 L).PosDef :=
  (realization (h:=6) (by decide) c.valid c.small).1.pd

theorem positive : 0 < D L := by
  have s : (partSum 6 L:ℚ) < 4*prodPart 6 L :=
    by exact_mod_cast partSum_lt (h:=6) (by decide) c.valid c.small
  exact sub_pos.mpr ((div_lt_iff₀ (pp L)).mpr s)

theorem basic : 4 * q (packed 6 L) 1 1 = W L := by
  have t := (packed_stats (h:=6) (by decide) c.valid).inverse_sum
  rw [W,eq_div_iff (pp L).ne']
  linarith only [t]

theorem mixed (h : Ordinary x) :
    4 * q (packed 6 L) 1 x = 4 * massOf L x - W L := by
  have t := (Extensions.packed_data h (Extensions.denom L)).2
  have main : q (packed 6 L) 1 x + q (packed 6 L) 1 1 = massOf L x := by
    rw [massOf,eq_div_iff (pp L).ne',mul_comm]
    exact t
  linarith only [main,c.basic]

theorem unshift (a : Fin L.sum → ℚ) :
    24 * q (model 6 L) a a =
    24 * q (packed 6 L) a a + 6*(4*q (packed 6 L) 1 a)^2 / D L := by
  have e := q_remove_ones (Extensions.packed_pd L) c.pd a
  apply sub_eq_iff_eq_add'.mp
  rw [eq_div_iff c.positive.ne',D,← c.basic,model]
  linarith only [e]

theorem single (h : Ordinary x) :
    24 * q (model 6 L) x x = 6*W L + 48*massOf L x + extra L x +
      6*(4*massOf L x - W L)^2/D L := by
  rw [c.unshift,c.mixed h]
  have t := (Extensions.packed_data h (Extensions.denom L)).1
  have m : 24 * (q (packed 6 L) x x - q (packed 6 L) 1 1) =
      48*massOf L x + extra L x := by
    rw [extra,add_sub_cancel,eq_div_iff (pp L).ne']
    linarith only [t]
  linarith only [m,c.basic]

theorem mean (hx : Ordinary x) (hy : Ordinary y) :
    6*W L + 6*(2*massOf L x + 2*massOf L y - W L)^2 / D L ≤
      6*(q (model 6 L) x x + q (model 6 L) y y + 2*q (model 6 L) x y) := by
  have e := c.unshift (avg x y)
  rw [avg_form _ c.pd, avg_linear] at e
  have s : 4*((q (packed 6 L) 1 x + q (packed 6 L) 1 y)/2) =
      2*massOf L x + 2*massOf L y - W L := by linarith only [c.mixed hx,c.mixed hy]
  rw [s] at e
  linarith only [e,c.basic,packed_min _ (avg_entries hx hy)]

end Core
end Order27.Forced
