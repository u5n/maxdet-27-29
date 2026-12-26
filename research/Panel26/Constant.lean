import Panel26.Box
import Panel26.Full

/-!
# The 26-row bound in the presence of a constant column

Together with the panel volume identity the uniform bound 70784 gives
the exact rational cap 316 · 7^12 on the normalized determinant.
-/
namespace Panel26
open Exact Matrix
open Exact.DoublePanel (others split_sum others_card)
variable {X : Sq 29} {T : SetN 29} {j : I} {p q r x y z : Row}

def combo (a b c : ℤ) (x y z : Row) : Row := fun i => a*x i + b*y i + c*z i

theorem norm_combo (sx : Sign x) (sy : Sign y) (sz : Sign z) (j : I) (a b c : ℤ) :
    ∑ i ∈ others j, (combo a b c x y z i)^2 =
    28*(a^2+b^2+c^2) + 2*(a*b*inner j x y + b*c*inner j y z + c*a*inner j z x) := by
  have e (i) : (combo a b c x y z i)^2 = (a^2+b^2+c^2) +
      2*(a*b*(x i*y i) + b*c*(y i*z i) + c*a*(z i*x i)) := by
    unfold combo
    linear_combination a^2*pm_sq (sx i) + b^2*pm_sq (sy i) + c^2*pm_sq (sz i)
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,others_card,
    ← Finset.mul_sum,inner]
  norm_num; ring

namespace FullFrame

theorem norm_bound (h : FullFrame X T j p q r) (sx : Sign x) (sy : Sign y) (sz : Sign z) :
    let a := minor p q y z
    let b := minor p q z x
    let c := minor p q x y
    14*(∑ i ∈ others j, (combo a b c x y z i)^2) ≤
       392*(|a|+|b|+|c|)^2 -
         2*(|a| *|b| *(|a|+|b|) + |a| *|c| *(|a|+|c|) + |b| *|c| *(|b|+|c|)) := by
  dsimp only
  rw [norm_combo sx sy sz]
  have u := h.pair sx sy sz
  have v := h.pair sy sz sx
  have w := h.pair sz sx sy
  dsimp only at u v w
  linarith only [u,v,w,sq_abs (minor p q y z),sq_abs (minor p q z x),
    sq_abs (minor p q x y)]

theorem volume_bound (h : FullFrame X T j p q r) (sx : Sign x) (sy : Sign y) (sz : Sign z) :
    |triple p q r x y z| ≤ 70784 := by
  let a := minor p q y z
  let b := minor p q z x
  let c := minor p q x y
  let v := combo a b c x y z
  have e : triple p q r x y z = v ⬝ᵥ r := by
    change a*(x ⬝ᵥ r) + b*(y ⬝ᵥ r) + c*(z ⬝ᵥ r) = v ⬝ᵥ r
    simp only [v,combo,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ej : |v j * r j| ≤ 28*(|a|+|b|+|c|) := by
    have s {t : Row} (ht : Sign t) : |t j| = 1 := by rcases ht j with d|d <;> simp [d]
    rw [abs_mul,h.special,show |(-28:ℤ)|=28 by decide,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by decide)
    refine (abs_add_le _ _).trans ((add_le_add ?_ ?_) : |a*x j+b*y j|+|c*z j| ≤ _)
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,s sx,s sy,mul_one,mul_one]
    rw [abs_mul,s sz,mul_one]
  have er : ∑ i ∈ others j, r i ^ 2 = 728 := by
    have eq := h.rr
    rw [dotProduct,split_sum _ j,h.special] at eq
    simp only [sq]
    omega
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (others j) v r
  rw [er,mul_comm (∑ i ∈ others j, v i ^ 2)] at cs
  rw [e,dotProduct,split_sum _ j]
  refine (abs_add_le _ _).trans ((add_le_add ej le_rfl).trans ?_)
  apply Cubic.finish (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (h.minor_bound sy sz) (h.minor_bound sz sx) (h.minor_bound sx sy) (h.norm_bound sx sy sz)
  rwa [sq_abs]

theorem bound (h : FullFrame X T j p q r) (s : Signs X)
    (size : T.card = 26) (pl : Flat.Plain (gram X) T 1) :
    X.det.natAbs ≤ 2^28 * (316*7^12) := by
  by_cases nz : X.det = 0
  · simp [nz]
  obtain ⟨k,l,m,t⟩ := missing size
  have d := t.identity p q r h.ker_p h.ker_q h.ker_r nz
  have g : triple p q r p q r = 14^2*1512 := by
    rw [triple,minor,minor,minor,h.pp,h.qq,h.rr,h.pq,h.pr,h.qr,
      dotProduct_comm q p,h.pq,dotProduct_comm r p,h.pr,dotProduct_comm r q,h.qr]
    decide
  rw [panel_volume s nz size pl,g] at d
  have v := h.volume_bound (x:=X k) (y:=X l) (z:=X m) (s k) (s l) (s m)
  have e := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at e
  zify
  apply (sq_le_sq₀ (abs_nonneg _) (by decide)).mp
  rw [sq_abs]
  norm_num at d e ⊢
  linarith only [e,d]

end FullFrame

theorem constant (s : Signs X) (size : T.card = 26)
    (pl : Flat.Plain (gram X) T 1) (col : ∀ i ∈ T, X i j = 1) :
    X.det.natAbs ≤ 2^28 * (316*7^12) := by
  obtain ⟨p,q,r,h⟩ := full s size pl col
  exact h.bound s size pl

#print axioms constant

end Panel26
