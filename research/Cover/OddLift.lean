import Exact.Basics

/-!
# Short odd vectors obstruct sign-Gram realization

Put det X = ± 2^(n-1) k. If an integral vector a satisfies
aᵀ G ≡ 0 mod 4 k² then aᵀ X ≡ 0 mod 2 k. Consequently each
coordinate of (a+k b)ᵀ X is an odd multiple of k whenever the
coordinate sum of b is odd. This gives a witness to impossibility
without enumerating individual columns of X.
-/
namespace Upper29.Cover.OddLift
open Exact Matrix

abbrev Z (n : ℕ) := Fin n → ℤ

variable {n : ℕ} {X : Sq (n+2)} {a b : Z (n+2)} {k : ℤ}

def Multiple (G : Sq (n+2)) (k : ℤ) (a : Z (n+2)) : Prop :=
  ∀ i, 4*k^2 ∣ (a ᵥ* G) i

def Length {m : ℕ} (G : Sq m) (v : Z m) := (v ᵥ* G) ⬝ᵥ v

theorem multiply (s : Signs X) (zero : k ≠ 0) (size : |X.det| = 2^(n+1)*k)
    (h : Multiple (gram X) k a) (j : Fin (n+2)) : 2*k ∣ (a ᵥ* X) j := by
  have scaled : 4*k^2*2^n ∣ ((a ᵥ* gram X) ᵥ* Xᵀ.adjugate) j := by
    change _ ∣ ∑ i, (a ᵥ* gram X) i * Xᵀ.adjugate i j
    refine Finset.dvd_sum fun i _ => mul_dvd_mul (h i) ?_
    exact sign_adj (n:=n+1) (trans_sign s) i j
  rw [gram,← vecMul_vecMul,vecMul_vecMul (a ᵥ* X),mul_adjugate,det_transpose,
      vecMul_smul,vecMul_one,Pi.smul_apply,smul_eq_mul] at scaled
  have div : 4*k^2*2^n ∣ |X.det| * (a ᵥ* X) j := by
    rcases le_total 0 X.det with t|t
    · rwa [abs_of_nonneg t]
    rwa [abs_of_nonpos t,neg_mul,dvd_neg]
  rw [size,show 4*k^2*2^n = (2^(n+1)*k)*(2*k) by ring] at div
  exact (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^(n+1)*k ≠ 0)).mp div

theorem odd_mul (s : Signs X) (parity : Odd (∑ i, b i)) (j : Fin (n+2)) :
    Odd ((b ᵥ* X) j) := by
  have sub : 2 ∣ (b ᵥ* X) j - ∑ i, b i := by
    change _ ∣ (∑ i, b i * X i j) - _
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rcases s i j with e|e <;> rw [e] <;> simp; omega
  rw [Int.odd_iff] at *
  omega

theorem each (s : Signs X) (zero : k ≠ 0) (size : |X.det| = 2^(n+1)*k)
    (h : Multiple (gram X) k a) (parity : Odd (∑ i, b i)) (j : Fin (n+2)) :
    k^2 ≤ (((a+k • b) ᵥ* X) j)^2 := by
  obtain ⟨x,hx⟩ := multiply s zero size h j
  obtain ⟨y,hy⟩ := odd_mul s parity j
  rw [add_vecMul,smul_vecMul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx,hy]
  have z : 1 ≤ (2*(x+y)+1)^2 := by
    have m : x+y ≤ -1 ∨ 0 ≤ x+y := by omega
    rcases m with p|p <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x+y+1)]
  rw [show 2*k*x+k*(2*y+1)=k*(2*(x+y)+1) by ring,mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) z

theorem length_eq {m : ℕ} (Y : Sq m) (v : Z m) :
    Length (gram Y) v = ∑ j, ((v ᵥ* Y) j)^2 := by
  rw [Length,gram,← vecMul_vecMul,← dotProduct_mulVec,mulVec_transpose]
  simp [dotProduct,sq]

theorem lower (s : Signs X) (zero : k ≠ 0) (size : |X.det| = 2^(n+1)*k)
    (h : Multiple (gram X) k a) (parity : Odd (∑ i, b i)) :
    ((n:ℤ)+2)*k^2 ≤ Length (gram X) (a+k • b) := by
  rw [length_eq]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each s zero size h parity j)

theorem rejects {G : Sq (n+2)} (s : Signs X) (size : |X.det| = 2^(n+1)*k) (zero : k ≠ 0)
    (h : Multiple G k a) (parity : Odd (∑ i, b i))
    (short : Length G (a+k • b) < ((n:ℤ)+2)*k^2) : gram X ≠ G := by
  rintro rfl
  exact (not_lt.mpr (lower s zero size h parity)) short

#check rejects
#print axioms rejects
end Upper29.Cover.OddLift
