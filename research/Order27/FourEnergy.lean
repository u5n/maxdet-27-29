import Order27.Boxes
import Order27.PackedEnergy

/-! # Cost and shifted occupancy for four-letter columns

The shift makes occupancy nonnegative even in a block consisting only
of entries equal to −5. The cost is nonnegative by a three-term
weighted Cauchy inequality, expanded here as a polynomial identity.
-/
namespace Order27.Four
open Matrix
open Extensions (head tail Denom q_cons)
variable {p r : ℕ} {L : List ℕ}

theorem weight_cast {d : Box} (h : d.ok r) :
    (d.weight r:ℚ) = 16 * (d.three*((r:ℚ)+3) + d.minus*((r:ℚ)+9) +
      2*d.seven*(2*(r:ℚ)+9) - ((d.three:ℚ)+2*d.seven-d.minus)^2) := by
  rcases d with ⟨t,m,s⟩
  change t+m+s ≤ r at h
  have pos : (t:ℚ)+m+s ≤ r := by exact_mod_cast h
  have ds : (((t+2*s-m+(m-(t+2*s)))^2:ℕ):ℚ) = ((t:ℚ)+2*s-m)^2 := by
    rcases le_total m (t+2*s) with z|z
    · rw [Nat.sub_eq_zero_of_le z,add_zero]
      push_cast [Nat.cast_sub z]
      rfl
    · rw [Nat.sub_eq_zero_of_le z,zero_add]
      push_cast [Nat.cast_sub z]
      ring
  have bound : (t:ℚ)+m+4*s ≥ 0 := by positivity
  have e : ((t:ℚ)+2*s-m)^2 ≤ (t:ℚ)*(r+3)+m*(r+9)+2*s*(2*(r:ℚ)+9) := by
    linarith only [mul_le_mul_of_nonneg_right pos bound,
      show (0:ℚ) ≤ 4*t*m+t*s+9*m*s+3*t+9*m+18*s by positivity]
  have ok : (t+2*s-m+(m-(t+2*s)))^2 ≤ t*(r+3)+m*(r+9)+2*s*(2*r+9) := by
    rw [← ds] at e
    exact_mod_cast e
  simp only [Box.weight,Nat.cast_mul,Nat.cast_sub ok,ds]
  push_cast
  rfl

theorem shift_cast {d : Box} (h : d.ok r) :
    (d.shift r:ℚ) = (r:ℚ)+d.three+2*d.seven-d.minus := by
  unfold Box.ok at h
  rw [Box.shift,Nat.cast_sub (by omega : d.minus ≤ r+d.three+2*d.seven)]
  push_cast
  rfl

theorem block_data {x : Fin r → ℚ} (h : Letters x) (den : 6+r ∣ p) :
    let D := dense 6 (Fin r)
    24 * p * (q D x x - q D 1 1) = cost p r (box x) ∧
      (p:ℚ) * (q D 1 x + 5*q D 1 1) = load p r (box x) := by
  let D := dense 6 (Fin r)
  let d := box x
  have n : (freq x (-1):ℚ)+d.three+d.minus+d.seven = r := by exact_mod_cast total h
  have sum : ∑ i, x i = -(r:ℚ)+4*d.three-4*d.minus+8*d.seven := by
    rw [sum_four h (fun t => t)]
    unfold d at *
    linarith only [n]
  have norm : x ⬝ᵥ x = (r:ℚ)+8*d.three+24*d.minus+48*d.seven := by
    rw [dotProduct,sum_four h (fun t => t*t)]
    unfold d at *
    linarith only [n]
  have xx := q_dense x x
  have ox := q_dense_one x
  have oo := q_dense_one (1 : Fin r → ℚ)
  simp only [Fintype.card_fin,norm,sum,Pi.one_apply,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at xx ox oo
  have a : 24 * (q D x x - q D 1 1) * (6+r) = d.weight r := by
    rw [weight_cast (box_valid h)]
    unfold D d at *
    linarith only [xx,oo]
  have b : (q D 1 x + 5*q D 1 1) * (6+r) = d.shift r := by
    rw [shift_cast (box_valid h)]
    unfold D d at *
    linarith only [ox,oo]
  have hp : (p:ℚ) = ↑(p / (6+r)) * (6+(r:ℚ)) := by exact_mod_cast (Nat.div_mul_cancel den).symm
  change 24 * p * (q D x x - q D 1 1) = cost p r d ∧
    (p:ℚ) * (q D 1 x + 5*q D 1 1) = load p r d
  rw [cost,load,Nat.cast_mul,Nat.cast_mul,hp,← a,← b]
  constructor <;> ring

theorem packed_data {x : Fin L.sum → ℚ} (h : Letters x) (den : Denom p L) :
    let D := packed 6 L
    24 * p * (q D x x - q D 1 1) = energy p L (digits L x) ∧
      (p:ℚ) * (q D 1 x + 5*q D 1 1) = occupancy p L (digits L x) := by
  induction L with
  | nil =>
    have : IsEmpty (Fin ([]:List ℕ).sum) := by rw [List.sum_nil]; infer_instance
    have z (v w : Fin ([]:List ℕ).sum → ℚ) : q (packed 6 []) v w = 0 := by
      rw [q, dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
    simp only [z,energy,occupancy,sub_zero,add_zero,mul_zero,Nat.cast_zero,and_self]
  | cons r L ih =>
    obtain ⟨a,b⟩ := block_data h.head (den r List.mem_cons_self)
    obtain ⟨c,d⟩ := ih h.tail (fun s hs => den s (List.mem_cons_of_mem _ hs))
    have one : head r L 1 = 1 := rfl
    have two : tail r L 1 = 1 := rfl
    simp only [q_cons,one,two,digits,energy,occupancy,Nat.cast_add]
    rw [← a,← b,← c,← d]
    constructor <;> ring

end Order27.Four
