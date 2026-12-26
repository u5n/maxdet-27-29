import Order29.Panel.Profile

/-!
# An exact two-dimensional area bound

A linear functional on a signed column sum is bounded by a support
function. Applying this twice requires enumerating signs over the
distinct column types only once. All upper bounds are checked by kernel
reduction over small integer lists.
-/
namespace Exact.DoublePanel
variable {k : I} {q r : V} {L : List Cell}

def support (a b : ℤ) (L : List Cell) := total (fun x y => |a*y-b*x|) L

theorem Profile.support (h : Profile q r L) (x : V) (sx : ∀ i, PM (x i)) (a b : ℤ) :
    |a * dot x r - b * dot x q| ≤ DoublePanel.support a b L := by
  unfold DoublePanel.support
  rw [← h]
  simp only [dot,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rcases sx i with v|v
  · simp [v]
  rw [v,show a*(-1*r i) - b*(-1*q i) = -(a*r i-b*q i) by ring,abs_neg]

def test (L : List Cell) : List Cell → ℤ → ℤ → Bool
  | [],a,b => decide (support a b L ≤ 1260)
  | c::t,a,b => test L t (a+c.count*c.a) (b+c.count*c.b) &&
                test L t (a-c.count*c.a) (b-c.count*c.b)

theorem test_sound (h : Profile q r L) (x : V) (sx : ∀ i, PM (x i))
    (T : List Cell) (a b : ℤ) (valid : test L T a b = true) :
    dot x q * b - dot x r * a + support (dot x q) (dot x r) T ≤ 1260 := by
  induction T generalizing a b with
  | nil =>
      rw [test,decide_eq_true_eq] at valid
      have e := (h.support x sx a b).trans valid
      simp only [support,total,add_zero]
      rw [abs_le] at e
      linarith only [e.1]
  | cons c t ih =>
      rw [test,Bool.and_eq_true] at valid
      rw [show support (dot x q) (dot x r) (c::t) =
          c.count * |dot x q*c.b - dot x r*c.a| + support (dot x q) (dot x r) t by rfl]
      by_cases u : 0 ≤ dot x q*c.b - dot x r*c.a
      · rw [abs_of_nonneg u]
        linarith only [ih _ _ valid.1]
      rw [abs_of_neg (lt_of_not_ge u)]
      linarith only [ih _ _ valid.2]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem tested : ∀ L ∈ family, test L L 0 0 = true := by
  decide +kernel

theorem Plane.box (h : Plane q r k) : Box q r 1260 := by
  intro x y sx sy
  have e := test_sound h.profile x sx _ 0 0 (tested _ h.member)
  rw [mul_zero,mul_zero,sub_zero,zero_add] at e
  exact (h.profile.support y sy (dot x q) (dot x r)).trans e

end Exact.DoublePanel
