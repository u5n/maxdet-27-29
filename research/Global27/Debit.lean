import Global27.Product
import Order27.Integral

/-! # The residual rank-one correction after eliminating the fifteen indices -/
namespace Global27.Width
open Matrix Order27 Hull
variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    {u : α → β} {d : β → ℕ} {H : Mat α} {x : α → ℚ}

def rate (s t : ℕ) : ℚ := t / (4*(42+s*t))

theorem rate_eq (s t : ℕ) :
    (24+s*base t)*rate s t = (t:ℚ)/7 := by
  unfold base rate
  field_simp
  ring

theorem Cells.cost (c : Cells H u d) (h : ∀ i, 0 < d (u i) → x i = d (u i)/7) :
    bill u d ≤ 28*q H x x := by
  let v := fun i => rate (fibre u (u i)) (d (u i))
  have nn (i) : 0 ≤ v i := by unfold v rate;positivity
  have one (i) : v i*(H *ᵥ v) i ≤ x i*v i := by
    rcases Nat.eq_zero_or_pos (d (u i)) with z|pos
    · simp [v,rate,z]
    have r := c.row i v nn (fun j e => by simp [v,e])
    rw [mul_comm (x i) (v i),h _ pos]
    exact mul_le_mul_of_nonneg_left (r.trans_eq (rate_eq _ _)) (nn i)
  have l : v ⬝ᵥ H *ᵥ v ≤ x ⬝ᵥ v := Finset.sum_le_sum (fun i _ => one i)
  have eq : bill u d = 28*(x ⬝ᵥ v) := by
    rw [bill,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases Nat.eq_zero_or_pos (d (u i)) with z|pos
    · simp [v,rate,debt,z]
    rw [h _ pos]
    dsimp [v,debt,rate]
    field_simp; ring
  have y := test_q c.pd x v
  linarith only [l,eq,y]

variable [Fintype β]

theorem Cells.cap (c : Cells H u d) (size : Fintype.card α=12) (hi : ∀ i, d i ≤ 7)
    (h : ∀ i, 0 < d (u i) → x i = d (u i)/7) (pos : 0 < 13-28*q H x x) :
    (28:ℚ)^14*H.det*(13-28*q H x x) < 4^26 * R^2 := by
  have le : 13-28*q H x x ≤ 13-bill u d := sub_le_sub_left (c.cost h) _
  have prod := c.product
  rw [size] at prod
  have w := tangent u d size hi (pos.le.trans le)
  calc
    _ = 28^14 * (H.det*(13-28*q H x x)) := by ring
    _ ≤ 28^14 * ((24^12 * volume u d)*(13-bill u d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul prod le pos.le (c.pd.det_pos.le.trans prod))
        (by norm_num)
    _ ≤ 28^14 * (24^12 * ((11/10)^12*(42/5))) := by
      rw [mul_assoc (24^12 : ℚ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (by norm_num)) (by norm_num)
    _ < _ := by norm_num [R]

end Global27.Width
