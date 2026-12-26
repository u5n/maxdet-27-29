import Order27.RankOne
import Exact.Partition

/-! # Integer partition weights and the closed expression

The recurrence is parameterized by h for diagonal 4h+3. The special
case h = 6 is linked to the pre-existing kernel enumeration in Exact.
-/
namespace Order27
open Exact.Blocks

def factor (h r : ℕ) := h^(r-1) * (h+r)
def mass (h r : ℕ) := r * h^(r-1)

def prodPart (h : ℕ) : List ℕ → ℕ
  | [] => 1
  | r :: L => factor h r * prodPart h L

def partSum (h : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: L => factor h r * partSum h L + mass h r * prodPart h L

def value (h : ℕ) (L : List ℕ) := 4 * prodPart h L - partSum h L

theorem prod_pos {h : ℕ} (hh : 0 < h) (L : List ℕ) : 0 < prodPart h L := by
  induction L with
  | nil => simp [prodPart]
  | cons r L ih => rw [prodPart, factor]; positivity

theorem mass_le (h : ℕ) {r : ℕ} (hr : 0 < r) :
    (h+1) * mass h r ≤ r * factor h r := by
  unfold mass factor
  calc
    _ = r * (h^(r-1) * (h+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem partSum_le (h : ℕ) {L : List ℕ} {cap : ℕ} (valid : fits cap L = true) :
    (h+1) * partSum h L ≤ L.sum * prodPart h L := by
  induction L generalizing cap with
  | nil => simp [partSum]
  | cons r L ih =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at valid
    rw [prodPart, partSum, List.sum_cons]
    calc
      _ = factor h r * ((h+1) * partSum h L) + ((h+1) * mass h r) * prodPart h L := by ring
      _ ≤ factor h r * (L.sum * prodPart h L) + (r * factor h r) * prodPart h L :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih valid.2))
          (Nat.mul_le_mul_right _ (mass_le h valid.1.1))
      _ = _ := by ring

theorem partSum_lt {h cap : ℕ} (hh : 0 < h) {L : List ℕ} (valid : fits cap L = true)
    (small : L.sum ≤ 4*h+3) : partSum h L < 4 * prodPart h L := by
  have lt := Nat.mul_lt_mul_of_pos_right (show L.sum < (h+1)*4 by omega) (prod_pos hh L)
  rw [Nat.mul_assoc] at lt
  exact lt_of_mul_lt_mul_left ((partSum_le h valid).trans_lt lt) (Nat.zero_le _)

theorem exact_weight (p w : ℕ) (L : List ℕ) :
    weight p w L = 4 * (p * prodPart 6 L) - (w * prodPart 6 L + p * partSum 6 L) := by
  induction L generalizing p w with
  | nil => simp [weight,prodPart,partSum]
  | cons r L ih =>
    rw [weight,ih,prodPart,partSum,c,factor,mass]
    congr 1 <;> ring

theorem value_six (L : List ℕ) : value 6 L = weight 1 0 L := by
  simp [value, exact_weight]

/-- The expression in the block extremum lemma, including the empty partition. -/
def blockExpr (h : ℕ) (L : List ℕ) : ℚ :=
  (h:ℚ)^(L.sum - L.length) * (L.map (fun r : ℕ => (h:ℚ)+r)).prod *
    (4 - (L.map (fun r : ℕ => (r:ℚ) / (h+r:ℚ))).sum)

theorem prodPart_formula (h : ℕ) {L : List ℕ} {cap : ℕ} (valid : fits cap L = true) :
    L.length ≤ L.sum ∧
    (prodPart h L : ℚ) = (h:ℚ)^(L.sum-L.length) * (L.map (fun r : ℕ => (h:ℚ)+r)).prod := by
  induction L generalizing cap with
  | nil => simp [prodPart]
  | cons r L ih =>
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨size,formula⟩ := ih valid.2
    rw [List.length_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    rw [prodPart, factor, List.map_cons, List.prod_cons,
      show r+L.sum-(L.length+1) = (r-1)+(L.sum-L.length) by omega, pow_add]
    push_cast
    rw [formula]
    ring

theorem partSum_formula {h : ℕ} (hh : 0 < h) (L : List ℕ) :
    (partSum h L : ℚ) =
      prodPart h L * (L.map (fun r : ℕ => (r:ℚ) / (h+r:ℚ))).sum := by
  induction L with
  | nil => simp [partSum]
  | cons r L ih =>
    rw [partSum, prodPart, mass, factor, List.map_cons, List.sum_cons]
    push_cast
    rw [ih]
    have pos : (0:ℚ) < h+r := by positivity
    field_simp
    ring

theorem value_formula {h cap : ℕ} (hh : 0 < h) {L : List ℕ} (valid : fits cap L = true)
    (small : L.sum ≤ 4*h+3) : (value h L : ℚ) = blockExpr h L := by
  rw [value, Nat.cast_sub (partSum_lt hh valid small).le, Nat.cast_mul, partSum_formula hh,
    (prodPart_formula h valid).2, blockExpr]
  push_cast
  ring

end Order27
