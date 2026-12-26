import Order27.Column

/-! # Exact cost and occupancy in the block diagonal quadratic form -/
namespace Order27.Extensions
open Matrix
variable {p r : ℕ} {L : List ℕ}

theorem block_data {x : Fin r → ℚ} (h : Ordinary x) (den : 6+r ∣ p) :
    let D := dense 6 (Fin r)
    24 * p * (q D x x - q D 1 1) = cost p r (count x) ∧
      (p:ℚ) * (q D 1 x + q D 1 1) = load p r (count x) := by
  let D := dense 6 (Fin r)
  have sum : ∑ i, x i = 4 * (count x:ℚ) - r := by
    rw [sum_column h (fun t => t)]
    ring
  have norm : x ⬝ᵥ x = (r:ℚ) + 8*count x := by
    rw [dotProduct, sum_column h (fun t => t*t)]
    ring
  have xx := q_dense x x
  have ox := q_dense_one x
  have oo := q_dense_one (1 : Fin r → ℚ)
  simp only [Fintype.card_fin, norm, sum, Pi.one_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at xx ox oo
  have a : 24 * (q D x x - q D 1 1) * (6+r) =
      16*(count x:ℚ)*(r+3-(count x:ℚ)) := by
    unfold D
    linarith only [xx,oo]
  have b : (q D 1 x + q D 1 1) * (6+r) = count x := by
    unfold D
    linarith only [ox,oo]
  have hp : (p:ℚ) = ↑(p / (6+r)) * (6+(r:ℚ)) := by
    exact_mod_cast (Nat.div_mul_cancel den).symm
  change 24 * p * (q D x x - q D 1 1) = _ ∧ (p:ℚ) * (q D 1 x + q D 1 1) = _
  rw [cost,load,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (show count x ≤ r+3 by have := count_le x; omega)]
  push_cast
  rw [hp,← a,← b]
  constructor <;> ring

theorem packed_pd (L : List ℕ) : (packed 6 L).PosDef := by
  induction L with
  | nil => exact PosDef.one
  | cons r L ih =>
    have s := schur_pd (dense_pd (h:=6) (by decide) (Fin r))
      (0 : Matrix (Fin r) (Fin L.sum) ℚ) (packed 6 L)
    simp only [transpose_zero, Matrix.zero_mul, sub_zero] at s
    exact (s.mpr ih).submatrix (divide r L).injective

theorem q_cons (r : ℕ) (L : List ℕ) (x y : Fin (r::L).sum → ℚ) :
    q (packed 6 (r::L)) x y = q (dense 6 (Fin r)) (head r L x) (head r L y) +
      q (packed 6 L) (tail r L x) (tail r L y) := by
  have h := dense_pd (h:=6) (by decide) (Fin r)
  have s := schur_pd h (0 : Matrix (Fin r) (Fin L.sum) ℚ) (packed 6 L)
  simp only [transpose_zero, Matrix.zero_mul, sub_zero] at s
  rw [packed,q_relabel,q_join h (packed_pd L) (s.mpr (packed_pd L))]
  rfl

theorem packed_data {x : Fin L.sum → ℚ} (h : Ordinary x) (den : Denom p L) :
    let D := packed 6 L
    24 * p * (q D x x - q D 1 1) = energy p L (digits L x) ∧
      (p:ℚ) * (q D 1 x + q D 1 1) = occupancy p L (digits L x) := by
  induction L with
  | nil =>
    have : IsEmpty (Fin ([]:List ℕ).sum) := by rw [List.sum_nil]; infer_instance
    have z (v w : Fin ([]:List ℕ).sum → ℚ) : q (packed 6 []) v w = 0 := by
      rw [q, dotProduct, Finset.univ_eq_empty, Finset.sum_empty]
    simp only [z,energy,occupancy,sub_zero,add_zero,mul_zero,Nat.cast_zero,and_self]
  | cons r L ih =>
    obtain ⟨a,b⟩ := block_data h.head (den r (List.mem_cons_self))
    obtain ⟨c,d⟩ := ih h.tail (fun s hs => den s (List.mem_cons_of_mem _ hs))
    have one : head r L 1 = 1 := rfl
    have two : tail r L 1 = 1 := rfl
    simp only [q_cons, one, two, digits, energy, occupancy, Nat.cast_add]
    rw [← a,← b,← c,← d]
    constructor <;> ring

end Order27.Extensions
