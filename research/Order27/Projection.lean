import Order27.Values
import Order27.ThresholdCheck

/-! # Necessary tests for individual columns of an exceptional pair

With one negative pair the required value is compared directly to the
putative maximum. With two disjoint pairs we use the common upper bound
for the other pair before testing each individual column.
-/
namespace Order27.Forced
open Extensions (Ordinary digits)

def Needed (n p w : ℕ) (s : ℚ) : Prop :=
  if n = 25 then 16*(negMax:ℚ) ≤ (d p w:ℚ)*s
  else 256*3456*(scale p w:ℚ)^2*floor ≤ (d p w:ℚ)*s*(base p w:ℚ)^2

theorem gate_of {p w n u : ℕ} {s : ℚ} (h : Needed n p w s)
    (le : 3456*(scale p w:ℚ)^2*s ≤ (u:ℚ)^2) : gate n p w u = true := by
  unfold Needed at h
  unfold gate
  by_cases e : n = 25
  · rw [ite_eq_left e] at h ⊢
    have cap : (55296:ℚ)*(scale p w:ℚ)^2*negMax ≤ (d p w:ℚ)*(u:ℚ)^2 := by
      calc
        _ = 3456*(scale p w:ℚ)^2*(16*(negMax:ℚ)) := by ring
        _ ≤ 3456*(scale p w:ℚ)^2*((d p w:ℚ)*s) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = (d p w:ℚ)*(3456*(scale p w:ℚ)^2*s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)
    exact decide_eq_true (by exact_mod_cast cap)
  · rw [ite_eq_right e] at h ⊢
    have cap : (55296:ℚ)^2*(scale p w:ℚ)^4*floor ≤
        (d p w:ℚ)*(u:ℚ)^2*(base p w:ℚ)^2 := by
      calc
        _ = 3456*(scale p w:ℚ)^2*(256*3456*(scale p w:ℚ)^2*floor) := by ring
        _ ≤ 3456*(scale p w:ℚ)^2*((d p w:ℚ)*s*(base p w:ℚ)^2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = (d p w:ℚ)*(3456*(scale p w:ℚ)^2*s)*(base p w:ℚ)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left le (by positivity)) (sq_nonneg _)
    exact decide_eq_true (by exact_mod_cast cap)

variable {L : List ℕ} {x y : Fin L.sum → ℚ} {n : ℕ}

noncomputable def testScore (L : List ℕ) (x y : Fin L.sum → ℚ) :=
  score 27 (form L x x) (form L y y) (form L x y) (-5)

noncomputable def traceBound (L : List ℕ) (x y : Fin L.sum → ℚ) :=
  bulk (form L x x) (form L y y) (form L x y)

structure Axis (L : List ℕ) (x y : Fin L.sum → ℚ) : Prop where
  core : Core L
  hx : Ordinary x
  hy : Ordinary y
  a : form L x x < 27
  c : form L y y < 27
  pos : 0 < testScore L x y

theorem Axis.bulk0 (a : Axis L x y) : 0 < traceBound L x y :=
  bulk_positive a.a a.c a.pos

theorem Axis.score_bound (a : Axis L x y) {u : ℕ}
    (cap : scale (P L) (M L)*traceBound L x y ≤ (u:ℚ)) :
    3456*(scale (P L) (M L):ℚ)^2*testScore L x y ≤ (u:ℚ)^2 := by
  calc
    _ = (scale (P L) (M L):ℚ)^2 * (3456*testScore L x y) := by ring
    _ ≤ (scale (P L) (M L):ℚ)^2 * (traceBound L x y)^2 :=
      mul_le_mul_of_nonneg_left (weighted_negative _ _ _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg a.core.scale_pos.le a.bulk0.le) cap _

theorem Axis.trace_upper (a : Axis L x y) :
    traceBound L x y ≤ estimate L - extra L x :=
  (a.core.tangent a.hx a.hy).trans (a.core.discount x)

theorem Axis.common (a : Axis L x y) : scale (P L) (M L)*traceBound L x y ≤
    (base (P L) (M L):ℚ) := by
  rw [a.core.cast_base]
  exact mul_le_mul_of_nonneg_left
    (a.trace_upper.trans (sub_le_self _ (extra_nonnegative x))) a.core.scale_pos.le

theorem Axis.swap (a : Axis L x y) : Axis L y x := by
  refine ⟨a.core,a.hy,a.hx,a.c,a.a,?_⟩
  rw [testScore,form,form,form,q_symm a.core.pd y x,score,mul_comm]
  exact a.pos

structure Projection (n : ℕ) (L : List ℕ) (x y : Fin L.sum → ℚ) : Prop extends Axis L x y where
  checked : negTest n (P L) (M L) L = true
  need : Needed n (P L) (M L) (testScore L x y)

namespace Projection
variable (a : Projection n L x y)
include a

theorem swap : Projection n L y x := by
  refine ⟨a.toAxis.swap,a.checked,?_⟩
  rw [testScore,form,form,form,q_symm a.core.pd y x,score,mul_comm]
  exact a.need

theorem passed :
    gate n (P L) (M L) (mixed (P L) (M L) (gap L)) = false ∧
    ∀ u ∈ allowed n (P L) (M L) L, ∀ v ∈ allowed n (P L) (M L) L,
      pairTest n (P L) (M L) (Extensions.occupancy (P L) L u)
        (Extensions.occupancy (P L) L v) (decide (u=v)) = true := by
  have h := a.checked
  have start := gate_of a.need (a.score_bound a.common)
  rw [negTest,ite_eq_left start] at h
  rw [Bool.and_eq_true] at h
  exact ⟨by simpa using h.1,fun u hu v hv =>
    List.all_eq_true.mp (List.all_eq_true.mp h.2 u hu) v hv⟩

theorem pure : digits L x ∈ binary L ∧ extra L x = 0 := by
  rcases robust x with full|le
  · exact full
  exfalso
  have cap : scale (P L) (M L)*traceBound L x y ≤
      (mixed (P L) (M L) (gap L):ℚ) := by
    unfold mixed
    apply le_trans _ (trunc _ _)
    rw [Nat.cast_mul,a.core.cast_base,← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (a.trace_upper.trans (sub_le_sub_left le _)) a.core.scale_pos.le
  have e := gate_of a.need (a.score_bound cap)
  rw [a.passed.1] at e
  contradiction

theorem eligible : digits L x ∈ allowed n (P L) (M L) L := by
  rw [allowed,List.mem_filter]
  refine ⟨a.pure.1,gate_of a.need (a.score_bound ?_)⟩
  exact (mul_le_mul_of_nonneg_left (a.core.tangent a.hx a.hy)
    a.core.scale_pos.le).trans (a.core.focus_bound x)

theorem pair_test : pairTest n (P L) (M L) (count L x) (count L y)
    (decide (digits L x = digits L y)) = true :=
  a.passed.2 _ a.eligible _ a.swap.eligible

end Projection
end Order27.Forced
