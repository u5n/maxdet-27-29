import Panel26.Volume
import Panel26.Algebra

/-!
# A uniform box bound on three projected sign rows

The two complementary vectors p,q have disjoint supports of weight 14.
A signed minor identity measures the loss in cross correlation of each
pair of rows. We keep these losses in the squared norm before Cauchy.
-/
namespace Panel26
open Exact Matrix
open Exact.DoublePanel (others split_sum others_card)
variable {X : Sq 29} {T : SetN 29} {j : I} {p q r x y z : Row}

def Sign (x : Row) := ∀ i, PM (x i)
def line (p q z : Row) (i : I) := p i * (z ⬝ᵥ q) - q i * (z ⬝ᵥ p)
def inner (j : I) (x y : Row) := ∑ i ∈ others j, x i * y i

theorem sum_bound (x p : Row) (sx : Sign x) (norm : p ⬝ᵥ p = 14) :
    |x ⬝ᵥ p| ≤ 14 := by
  rw [← norm,dotProduct,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have v : |x i| = 1 := by rcases sx i with a|a <;> simp [a]
  rw [abs_mul,v,one_mul]
  rcases le_total 0 (p i) with a|a
  · rw [abs_of_nonneg a]
    by_cases b : p i = 0
    · simp [b]
    nlinarith [show 1 ≤ p i by omega]
  rw [abs_of_nonpos a]
  by_cases b : p i = 0
  · simp [b]
  nlinarith [show p i ≤ -1 by omega]

namespace FullFrame

theorem minor_bound (h : FullFrame X T j p q r) (sy : Sign y) (sz : Sign z) :
    |minor p q y z| ≤ 392 := by
  have a := mul_le_mul (sum_bound y p sy h.pp) (sum_bound z q sz h.qq)
    (abs_nonneg _) (by decide)
  have b := mul_le_mul (sum_bound y q sy h.qq) (sum_bound z p sz h.pp)
    (abs_nonneg _) (by decide)
  unfold minor
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add a b

theorem line_bound (h : FullFrame X T j p q r) (sz : Sign z)
    (i) (hi : i ∈ others j) : |line p q z i| ≤ 14 := by
  rcases h.partition i (Finset.mem_erase.mp hi).1 with ⟨e,m⟩|⟨m,e⟩
  · rcases e with e|e <;> simpa [line,m,e] using sum_bound z q sz h.qq
  rcases e with e|e <;> simpa [line,m,e] using sum_bound z p sz h.pp

theorem proj (h : FullFrame X T j p q r) (y z : Row) :
    minor p q y z = ∑ i ∈ others j, y i * line p q z i := by
  have a : y ⬝ᵥ p = ∑ i ∈ others j, y i * p i := by
    rw [dotProduct,split_sum _ j,h.zero_p,mul_zero,zero_add]
  have b : y ⬝ᵥ q = ∑ i ∈ others j, y i * q i := by
    rw [dotProduct,split_sum _ j,h.zero_q,mul_zero,zero_add]
  rw [minor,a,b,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold line;ring

theorem penalty (h : FullFrame X T j p q r) (sx : Sign x) (sy : Sign y)
    (sz : Sign z) {t : ℤ} (st : PM t) :
    |minor p q y z + t * minor p q z x| ≤ 14 * (28 - t * inner j x y) := by
  have swap : minor p q z x = -minor p q x z := by unfold minor;ring
  rw [swap,h.proj y z,h.proj x z,mul_neg,← sub_eq_add_neg,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have total : (28:ℤ) = ∑ _i ∈ others j, (1:ℤ) := by
    rw [Finset.sum_const,others_card];norm_num
  rw [total,inner,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [show y i * line p q z i - t*(x i*line p q z i) =
    line p q z i * (y i-t*x i) by ring,abs_mul]
  have e : |y i-t*x i| = 1-t*(x i*y i) := by
    rcases st with u|u <;> rcases sx i with v|v <;> rcases sy i with w|w <;>
      norm_num [u,v,w]
  exact (mul_le_mul_of_nonneg_right (h.line_bound sz i hi) (abs_nonneg _)).trans_eq (by rw [e])

theorem pair (h : FullFrame X T j p q r) (sx : Sign x) (sy : Sign y) (sz : Sign z) :
    let a := minor p q y z
    let b := minor p q z x
    14 * (a*b*inner j x y) ≤ |a| * |b| * (392- |a| - |b|) := by
  let a := minor p q y z
  let b := minor p q z x
  have m : |a+b| ≤ 14*(28-inner j x y) := by
    simpa [a,b] using h.penalty sx sy sz (t:=1) (.inl rfl)
  have n : |a-b| ≤ 14*(28+inner j x y) := by
    simpa [a,b,sub_eq_add_neg] using h.penalty sx sy sz (t:=-1) (.inr rfl)
  have t : 14 * (a*b*inner j x y) ≤ |a| * |b| * (392- |a| - |b|) := by
    have plus (eq : |a| * |b| = a*b) (add : |a+b| = |a|+|b|) :
        14*(a*b*inner j x y) ≤ |a| * |b| * (392- |a| - |b|) := by
      rw [show 14*(a*b*inner j x y) = |a| * |b| * (14*inner j x y) by rw [eq];ring]
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have minus (eq : |a| * |b| = -(a*b)) (sub : |a-b| = |a|+|b|) :
        14*(a*b*inner j x y) ≤ |a| * |b| * (392- |a| - |b|) := by
      rw [show 14*(a*b*inner j x y) = |a| * |b| * (-14*inner j x y) by rw [eq];ring]
      exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rcases le_total 0 a with u|u <;> rcases le_total 0 b with v|v
    · apply plus
      · rw [abs_of_nonneg u,abs_of_nonneg v]
      rw [abs_of_nonneg u,abs_of_nonneg v,abs_of_nonneg (add_nonneg u v)]
    · apply minus
      · rw [abs_of_nonneg u,abs_of_nonpos v,mul_neg]
      rw [abs_of_nonneg u,abs_of_nonpos v,abs_of_nonneg (sub_nonneg.mpr (v.trans u))]
      ring
    · apply minus
      · rw [abs_of_nonpos u,abs_of_nonneg v,neg_mul]
      rw [abs_of_nonpos u,abs_of_nonneg v,abs_of_nonpos (sub_nonpos.mpr (u.trans v))]
      ring
    apply plus
    · rw [abs_of_nonpos u,abs_of_nonpos v,neg_mul_neg]
    rw [abs_of_nonpos u,abs_of_nonpos v,abs_of_nonpos (add_nonpos u v)]
    ring
  exact t

end FullFrame
end Panel26
