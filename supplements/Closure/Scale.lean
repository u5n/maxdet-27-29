import Closure.Split
namespace Exact.Tree
open Matrix
variable {n k d r u : ℕ} {G : Sq n} {bad : List Item}

/-- Every cofactor has the full row-difference divisor, including at
matrices not known to come from a sign matrix. -/
theorem cofactor_dvd {A : Sq (n+2)} (h : ∀ i j, 4 ∣ A i j - (n+2:ℕ)) (i j) :
    (2:ℤ)^(2*n) ∣ A.adjugate i j := by
  rw [adjugate_fin_succ_eq_det_submatrix,pow_mul]
  apply dvd_mul_of_dvd_right
  exact minor_dvd h j.succAbove i.succAbove

def invScale (A : Sq n) : Sq n :=
  Matrix.of fun i j => A.adjugate i j / (2:ℤ)^(2*(n-2))

theorem scale_eq {A : Sq (n+2)} (h : ∀ i j, 4 ∣ A i j - (n+2:ℕ)) :
    (2^(2*n) : ℤ) • invScale A = A.adjugate := by
  ext i j
  exact Int.mul_ediv_cancel' (cofactor_dvd h i j)

theorem scale_product {A : Sq (n+2)} (h : ∀ i j, 4 ∣ A i j - (n+2:ℕ))
    (eq : A.det = cut (n+2) k) : Product A (invScale A) k := by
  have hh : A.det = (2:ℤ)^(2*n) * (4*(k:ℤ)^2) := by
    rw [eq,cut,show n+2-1=n+1 by omega]
    push_cast
    rw [pow_succ,two_mul n,pow_add]
    ring
  have zz : (2^(2*n) : ℤ) • (A * invScale A) =
      (2^(2*n) : ℤ) • ((4*(k:ℤ)^2) • (1 : Sq (n+2))) := by
    rw [← Matrix.mul_smul,scale_eq h,mul_adjugate,hh,mul_smul]
  unfold Product
  ext i j
  exact mul_left_cancel₀ (by positivity : (2:ℤ)^(2*n) ≠ 0)
    (congrArg (fun M : Sq (n+2) => M i j) zz)

theorem product_unique {A K B : Sq n} (nz : A.det ≠ 0)
    (a : Product A K k) (b : Product A B k) : K = B := by
  have e : A * K = A * B := Eq.trans a (Eq.symm b)
  have u := congrArg (fun M => A.adjugate * M) e
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul,smul_mul,smul_mul,
    one_mul,one_mul] at u
  ext i j
  exact mul_left_cancel₀ nz (congrArg (fun M : Sq n => M i j) u)

theorem generated_product {A : Sq (n+2)}
    (mem : (k,A) ∈ generate (n+2) r u bad) :
    0 < k ∧ A.det = cut (n+2) k ∧ Product A (invScale A) k := by
  obtain ⟨gt,_,eq,res,_⟩ := metadata mem
  exact ⟨by omega,eq,scale_product res eq⟩

theorem generated_product27 {A : Sq 27} (mem : (k,A) ∈ live27) :
    0 < k ∧ A.det = cut 27 k ∧ Product A (invScale A) k :=
  generated_product (n:=25) mem

theorem generated_product29 {A : Sq 29} (mem : (k,A) ∈ live29) :
    0 < k ∧ A.det = cut 29 k ∧ Product A (invScale A) k :=
  generated_product (n:=27) mem

end Exact.Tree
