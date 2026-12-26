import Order27.Coupling

/-! # Exact single-exception upper bounds over a clustered 25-core -/
namespace Order27.Forced
open Extensions (Ordinary digits)
variable {L : List ℕ} {x y : Fin L.sum → ℚ}

namespace Core
variable (c : Core L)
include c

theorem pos_column (size : L.sum = 25) (hx : Ordinary x) :
    (d (P L) (M L):ℚ)*(680-40*form L x x) ≤ 16*posMax := by
  by_contra! large
  have p : (0:ℚ) < P L := pp L
  have m := c.hM
  have dd := c.d_pos
  let upper := d (P L) (M L)*(2160*P L-120*M L)
  let lower := 48*P L*posMax
  have clear : (upper:ℚ) = (d (P L) (M L):ℚ)*P L*(2160-120*W L) := by
    unfold upper
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 120*M L ≤ 2160*P L)]
    push_cast
    rw [cast_M]
    ring
  have vp : (lower:ℚ) + 5*d (P L) (M L)*(P L:ℚ)*extra L x < (upper:ℚ) := by
    have a := mul_lt_mul_of_pos_left large p
    have b := mul_le_mul_of_nonneg_left (c.positive_column hx) (mul_nonneg dd.le p.le)
    rw [clear]
    unfold lower
    push_cast
    unfold form at a
    linarith only [a,b]
  have lo : lower ≤ upper := by
    have e := mul_nonneg (show (0:ℚ) ≤ 5*d (P L) (M L)*(P L:ℚ) by positivity)
      (extra_nonnegative x)
    have le : (lower:ℚ) < upper := by linarith only [vp,e]
    exact_mod_cast le.le
  have test := (pass25 (size ▸ c.valid) size).2
  rw [posTest,ite_eq_right lo.not_gt,Bool.and_eq_true,decide_eq_true_eq] at test
  rcases robust x with ⟨binary,e⟩|gap'
  · have u := of_decide_eq_true (List.all_eq_true.mp test.2 _ binary)
    have bound : 680*(d (P L) (M L):ℚ)*Z L ≤
        16*(posMax:ℚ)*Z L + 40*(d (P L) (M L):ℚ)*diagNum L x := by exact_mod_cast u
    rw [diagNum,c.exact_form hx e] at bound
    have lt := mul_lt_mul_of_pos_right large c.z_pos
    unfold Z at bound
    unfold form at lt
    linarith only [lt,bound]
  · have t : (upper:ℚ) < lower + 5*d (P L) (M L)*(P L:ℚ)*gap L := by
      exact_mod_cast test.1
    have bad := mul_le_mul_of_nonneg_left gap'
      (show (0:ℚ) ≤ 5*d (P L) (M L)*(P L:ℚ) by positivity)
    linarith only [vp,t,bad]

theorem pos_pair (size : L.sum = 25) (hx : Ordinary x) (hy : Ordinary y)
    (f : Frame (form L x x) (form L y y) (form L x y) 7) :
    (d (P L) (M L):ℚ)*score 27 (form L x x) (form L y y) (form L x y) 7 ≤ 16*posMax := by
  have e := mul_le_mul_of_nonneg_left (weighted_positive f) c.d_pos.le
  linarith only [e,c.pos_column size hx,c.pos_column size hy]

theorem neg_pair (size : L.sum = 25) (hx : Ordinary x) (hy : Ordinary y)
    (f : Frame (form L x x) (form L y y) (form L x y) (-5)) :
    (d (P L) (M L):ℚ)*testScore L x y ≤ 16*negMax := by
  by_contra! large
  have a : Axis L x y := ⟨c,hx,hy,f.a,f.c,lt_of_lt_of_le (by norm_num [low]) f.large⟩
  have t : Needed 25 (P L) (M L) (testScore L x y) := by
    rw [Needed,ite_eq_left rfl]
    exact large.le
  have h : Projection 25 L x y := ⟨a,(pass25 (size ▸ c.valid) size).1,t⟩
  exact large.not_ge (neg_single_bound h (by linarith only [(abs_lt.mp f.abs_lt).1]))

end Core

theorem projection_of_two (size : L.sum = 23) {u v : Fin L.sum → ℚ}
    (a : Axis L x y) (b : Axis L u v)
    (big : 256*(floor:ℚ) ≤ (d (P L) (M L):ℚ)*testScore L x y*testScore L u v) :
    Projection 23 L x y := by
  refine ⟨a,pass23 (size ▸ a.core.valid) size,?_⟩
  rw [Needed,ite_eq_right (by decide : 23 ≠ 25)]
  have l := mul_le_mul_of_nonneg_right big
    (show (0:ℚ) ≤ 3456*(scale (P L) (M L):ℚ)^2 by positivity)
  have h := mul_le_mul_of_nonneg_left (b.score_bound b.common)
    (mul_nonneg a.core.d_pos.le a.pos.le)
  linarith only [l,h]

theorem impossible_two (size : L.sum = 23) {u v : Fin L.sum → ℚ}
    (a : Axis L x y) (b : Axis L u v)
    (big : 256*(floor:ℚ) ≤ (d (P L) (M L):ℚ)*testScore L x y*testScore L u v)
    {e : ℚ} (letters : e = -1 ∨ e = 3)
    (loss : 27-form L x x ≤ 129/5 → 27-form L u u ≤ 129/5 →
      39/50 ≤ |e-form L x u| →
      256*(floor:ℚ)*184900 ≤
        (d (P L) (M L):ℚ)*testScore L x y*testScore L u v*(184900-169)) : False := by
  have ab := projection_of_two size a b big
  have ba := projection_of_two size b a (by linarith only [big])
  obtain ⟨x1,x2,x3⟩ := separation ab ba
  have u1 := (separation ba ab).1
  have gap : 39/50 ≤ |e-form L x u| := by
    rcases letters with rfl|rfl
    · exact le_trans (by linarith only [x2]) (neg_le_abs _)
    · exact le_trans (by linarith only [x3]) (le_abs_self _)
  have cap := loss (by linarith only [x1]) (by linarith only [u1]) gap
  have nn := mul_nonneg a.core.d_pos.le (sq_nonneg (testScore L x y-testScore L u v))
  linarith only [cap,disjoint_bound ab,disjoint_bound ba,nn]

end Order27.Forced
