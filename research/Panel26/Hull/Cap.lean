import Panel26.Hull.Discrete

/-!
# Every constant-column 26-panel is strictly below the value 315·7¹²

Parity of a signed inner product and equality in a product of bounded
integers give the local divisibility conditions for the discrete envelope.
-/

namespace Panel26.Hull
open Exact Matrix
open Exact.DoublePanel (others split_sum)
variable {X : Sq 29} {T : SetN 29} {j : I} {p q r x y z : Row}

private theorem parity (x p : Row) (sx : Sign x) (norm : p ⬝ᵥ p = 14) :
    2 ∣ x ⬝ᵥ p := by
  have e : 2 ∣ p ⬝ᵥ p - x ⬝ᵥ p := by
    rw [dotProduct,dotProduct,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rcases sx i with u|u <;> rcases Int.even_or_odd (p i) with ⟨a,v⟩|⟨a,v⟩
    · exact ⟨a*(2*a-1),by rw [u,v];ring⟩
    · exact ⟨a*(2*a+1),by rw [u,v];ring⟩
    · exact ⟨a*(2*a+1),by rw [u,v];ring⟩
    · exact ⟨(a+1)*(2*a+1),by rw [u,v];ring⟩
  rw [norm] at e
  omega

private theorem saturated {a b : ℤ} (ha : |a| ≤ 14) (hb : |b| ≤ 14)
    (big : 182 < |a| * |b|) : 14 ∣ a ∧ 14 ∣ b := by
  have x : |a| = 14 := by
    by_contra g
    have h := mul_le_mul (show |a| ≤ 13 by omega) hb (abs_nonneg _) (by decide)
    omega
  have y : |b| = 14 := by
    rw [x] at big
    omega
  rw [← Int.natCast_natAbs] at x y
  omega

private theorem minor_valid (h : FullFrame X T j p q r)
    (sx : Sign x) (sy : Sign y) (sz : Sign z) :
    Discrete.Valid |minor p q y z| |minor p q z x| |minor p q x y| := by
  have a := sum_bound y p sy h.pp
  have b := sum_bound y q sy h.qq
  have c := sum_bound z p sz h.pp
  have d := sum_bound z q sz h.qq
  have ad := mul_le_mul a d (abs_nonneg _) (by decide)
  have bc := mul_le_mul b c (abs_nonneg _) (by decide)
  have upper : |minor p q y z| ≤ |y ⬝ᵥ p| * |z ⬝ᵥ q| + |y ⬝ᵥ q| * |z ⬝ᵥ p| := by
    rw [minor,← abs_mul,← abs_mul]
    exact abs_sub _ _
  by_cases low : |minor p q y z| ≤ 378
  · exact .inl low
  obtain ⟨u,v⟩ := saturated a d (by omega)
  obtain ⟨w,t⟩ := saturated b c (by omega)
  have step {u v : ℤ} (a : 14 ∣ u) (b : 14 ∣ v) : 196 ∣ u*v := by
    simpa only [show (14:ℤ)*14=196 by decide] using mul_dvd_mul a b
  have m : 196 ∣ minor p q y z := dvd_sub (step u v) (step w t)
  have pos : |minor p q y z| = 392 := by
    have k := h.minor_bound sy sz
    rw [← Int.natCast_natAbs] at k low ⊢
    omega
  have f := parity x p sx h.pp
  have g := parity x q sx h.qq
  refine .inr ⟨pos,?_,?_⟩
  · have e : 28 ∣ minor p q z x := by
      rw [show (28:ℤ) = 14*2 by decide]
      exact dvd_sub (mul_dvd_mul t g) (mul_dvd_mul v f)
    rw [← Int.natCast_natAbs]
    omega
  have e : 28 ∣ minor p q x y := by
    rw [show (28:ℤ) = 2*14 by decide]
    exact dvd_sub (mul_dvd_mul f w) (mul_dvd_mul g u)
  rw [← Int.natCast_natAbs]
  omega

theorem strict_volume (h : FullFrame X T j p q r) (sx : Sign x) (sy : Sign y) (sz : Sign z) :
    |triple p q r x y z| ≤ 70559 := by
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
  apply Discrete.finish (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (minor_valid h sx sy sz) (minor_valid h sy sz sx) (minor_valid h sz sx sy) (h.norm_bound sx sy sz)
  rwa [sq_abs]

theorem strict_cap (h : FullFrame X T j p q r) (s : Signs X)
    (size : T.card = 26) (pl : Flat.Plain (gram X) T 1) :
    X.det.natAbs < 2^28 * (315*7^12) := by
  by_cases nz : X.det = 0
  · rw [nz];decide
  obtain ⟨k,l,m,t⟩ := missing size
  have d := t.identity p q r h.ker_p h.ker_q h.ker_r nz
  have g : triple p q r p q r = 14^2*1512 := by
    rw [triple,minor,minor,minor,h.pp,h.qq,h.rr,h.pq,h.pr,h.qr,
      dotProduct_comm q p,h.pq,dotProduct_comm r p,h.pr,dotProduct_comm r q,h.qr]
    decide
  rw [panel_volume s nz size pl,g] at d
  have v := strict_volume h (x:=X k) (y:=X l) (z:=X m) (s k) (s l) (s m)
  have e := pow_le_pow_left₀ (abs_nonneg _) v 2
  rw [sq_abs] at e
  zify
  apply (sq_lt_sq₀ (abs_nonneg _) (by decide)).mp
  rw [sq_abs]
  norm_num at d e ⊢
  linarith only [e,d]

theorem below (s : Signs X) (size : T.card = 26)
    (pl : Flat.Plain (gram X) T 1) (col : ∀ i ∈ T, X i j = 1) :
    X.det.natAbs < 2^28 * (315*7^12) := by
  obtain ⟨p,q,r,h⟩ := full s size pl col
  exact strict_cap h s size pl

#print axioms below

end Panel26.Hull
