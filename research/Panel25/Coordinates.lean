import Panel25.Complement
import Panel25.Kernel

/-!
# Orthogonal coordinates and their parity
-/
namespace Panel25
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {i j k : I} {p q r x : Row}

def Signed (x : Row) : Prop := ∀ i, PM (x i)

structure Arm (j : I) (p : Row) : Prop where
  signs : ∀ k, k ≠ j → PM (p k)
  zero : p j = 0

def coeff (p x : Row) : ℤ := (x ⬝ᵥ p) / 2
def z (X : Sq 29) (j : I) (x : Row) (i : I) := coeff (cut j (X i)) x
def height (X : Sq 29) (T : SetN 29) (j : I) (x : Row) :=
  2*(∑ i ∈ T, z X j x i) - 28*x j
def proj (X : Sq 29) (T : SetN 29) (j : I) (p q r x : Row) : V :=
  ⟨coeff p x, coeff q x, coeff r x, height X T j x⟩

theorem Signed.neg (s : Signed x) : Signed (-x) := by
  intro i
  rcases s i with h|h <;> simp [PM,h]

theorem Arm.neg (h : Arm j p) : Arm j (-p) := by
  refine ⟨?_,by simp [h.zero]⟩
  intro k hk
  rcases h.signs k hk with a|a <;> simp [PM,a]

theorem Arm.norm (h : Arm j p) : p ⬝ᵥ p = 28 := by
  have t (k : I) : p k * p k = 1 - if k=j then 1 else (0:ℤ) := by
    by_cases e : k=j
    · subst k; simp [h.zero]
    · simp [e,pm_sq (h.signs k e)]
  simp [dotProduct,t,Finset.sum_sub_distrib,I]

theorem Arm.two (h : Arm j p) (s : Signed x) : 2 * coeff p x = x ⬝ᵥ p := by
  have d : 2 ∣ p ⬝ᵥ p - x ⬝ᵥ p := by
    rw [dotProduct,dotProduct,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    by_cases e : i=j
    · subst i;simp [h.zero]
    rcases h.signs i e with a|a <;> rcases s i with b|b <;> rw [a,b] <;> decide
  rw [h.norm] at d
  unfold coeff
  omega

theorem Arm.parity (a : Arm j p) (b : Arm j q) (s : Signed x) (pq : p ⬝ᵥ q = 0) :
    coeff p x % 2 = coeff q x % 2 := by
  have d : 4 ∣ p ⬝ᵥ p - p ⬝ᵥ q - (x ⬝ᵥ p - x ⬝ᵥ q) := by
    simp only [dotProduct,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    by_cases e : i=j
    · subst i;simp [a.zero,b.zero]
    rcases a.signs i e with u|u <;> rcases b.signs i e with v|v <;>
      rcases s i with w|w <;> rw [u,v,w] <;> decide
  rw [a.norm,pq,← a.two s,← b.two s] at d
  omega

private theorem Arm.add_bound (a : Arm j p) (b : Arm j q) (s : Signed x)
    (pq : p ⬝ᵥ q = 0) : coeff p x + coeff q x ≤ 14 := by
  have t : x ⬝ᵥ p + x ⬝ᵥ q ≤ p ⬝ᵥ p + p ⬝ᵥ q := by
    simp only [dotProduct,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases e : i=j
    · subst i;simp [a.zero,b.zero]
    rcases a.signs i e with u|u <;> rcases b.signs i e with v|v <;>
      rcases s i with w|w <;> rw [u,v,w] <;> decide
  rw [a.norm,pq,← a.two s,← b.two s] at t
  omega

theorem Arm.neg_left (a : Arm j p) (s : Signed x) : coeff (-p) x = -coeff p x := by
  have k := a.neg.two s
  rw [dotProduct_neg,← a.two s] at k
  omega

theorem Arm.neg_right (a : Arm j p) (s : Signed x) : coeff p (-x) = -coeff p x := by
  have k := a.two s.neg
  rw [neg_dotProduct,← a.two s] at k
  omega

theorem Arm.joint (a : Arm j p) (b : Arm j q) (s : Signed x) (pq : p ⬝ᵥ q = 0) :
    (coeff p x).natAbs + (coeff q x).natAbs ≤ 14 := by
  have k := a.add_bound b s pq
  have l := a.add_bound b.neg s (by rw [dotProduct_neg,pq,neg_zero])
  have m := a.neg.add_bound b s (by rw [neg_dotProduct,pq,neg_zero])
  have n := a.neg.add_bound b.neg s (by rw [neg_dotProduct,dotProduct_neg,pq,neg_zero,neg_zero])
  rw [b.neg_left s] at l n
  rw [a.neg_left s] at m n
  omega

theorem Full.arm (h : Full X T j) (i : I) : Arm j (cut j (X i)) := by
  refine ⟨?_,by simp [cut]⟩
  intro k hk
  simpa only [cut,ite_eq_right hk,PM] using h.signs i k

theorem Full.two_z (h : Full X T j) (s : Signed x) (hi : i ∈ T) :
    2*z X j x i = X i ⬝ᵥ x - x j := by
  rw [z,(h.arm i).two s,dotProduct_comm,h.cut_dot hi]

namespace Finish
variable (f : Finish X T j p q r)
include f

theorem ap : Arm j p := ⟨f.sp,f.zp⟩
theorem aq : Arm j q := ⟨f.sq,f.zq⟩
theorem ar : Arm j r := ⟨f.sr,f.zr⟩

theorem parity (h : Full X T j) (s : Signed x) (hi : i ∈ T) :
    z X j x i % 2 = coeff p x % 2 := by
  apply (h.arm i).parity f.ap s
  rw [h.cut_dot hi,f.xp i hi,f.zp,sub_zero]

end Finish
end Panel25
