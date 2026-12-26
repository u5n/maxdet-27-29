import Panel25.Coordinates
import Panel25.Metrics

/-!
# Four orthogonal integral null vectors
-/
namespace Panel25
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {i j : I} {p q r x : Row}

def long (X : Sq 29) (T : SetN 29) (j : I) : Row :=
  fun k => (∑ i ∈ T, X i k) - if k=j then 53 else 0

theorem long_dot (X : Sq 29) (T : SetN 29) (j : I) (v : Row) :
    long X T j ⬝ᵥ v = ∑ i ∈ T, X i ⬝ᵥ v - 53 * v j := by
  simp only [long,dotProduct,sub_mul,Finset.sum_mul,ite_mul,zero_mul,
    Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rw [Finset.sum_comm]

theorem Full.long_zero (h : Full X T j) (hi : i ∈ T) : X i ⬝ᵥ long X T j = 0 := by
  rw [dotProduct_comm,long_dot,h.column i hi]
  have k (l : I) (hl : l ∈ T) : X l ⬝ᵥ X i = (if i=l then 28 else 0) + 1 := h.entry hl hi
  rw [Finset.sum_congr rfl k]
  simp [hi,Finset.sum_add_distrib,h.size]

theorem Full.long_norm (h : Full X T j) : long X T j ⬝ᵥ long X T j = 1484 := by
  have spe : long X T j j = -28 := by
    rw [long, Finset.sum_congr rfl h.column]
    simp [h.size]
  rw [long_dot,Finset.sum_eq_zero (fun _ hi => h.long_zero hi),spe]
  decide

theorem long_orth (v : Row) (z : v j = 0) (k : ∀ i ∈ T, X i ⬝ᵥ v = 0) :
    v ⬝ᵥ long X T j = 0 := by
  rw [dotProduct_comm,long_dot,Finset.sum_eq_zero k,z,mul_zero,sub_zero]

theorem Full.long_height (h : Full X T j) (s : Signed x) :
    x ⬝ᵥ long X T j = height X T j x := by
  have k (i : I) (hi : i ∈ T) : X i ⬝ᵥ x = 2*z X j x i + x j := by
    have := h.two_z s hi
    omega
  rw [dotProduct_comm,long_dot,Finset.sum_congr rfl k,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,h.size,nsmul_eq_mul,height]
  norm_num
  ring

def basis (X : Sq 29) (T : SetN 29) (j : I) (p q r : Row) : Fin 4 → Row :=
  ![p,q,r,long X T j]

def dots (U V : Fin 4 → Row) : Sq 4 := Matrix.of fun a b => U a ⬝ᵥ V b

theorem Finish.null (f : Finish X T j p q r) (h : Full X T j) (hi : i ∈ T) (a : Fin 4) :
    X i ⬝ᵥ basis X T j p q r a = 0 := by
  fin_cases a
  · exact f.xp i hi
  · exact f.xq i hi
  · exact f.xr i hi
  · exact h.long_zero hi

theorem Finish.norm_det (f : Finish X T j p q r) (h : Full X T j) :
    (dots (basis X T j p q r) (basis X T j p q r)).det = 28^3 * 1484 := by
  have u := long_orth p f.zp f.xp
  have v := long_orth q f.zq f.xq
  have t := long_orth r f.zr f.xr
  have eq : dots (basis X T j p q r) (basis X T j p q r) =
      diagonal (![28,28,28,1484] : Fin 4 → ℤ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [dots,basis,diagonal_apply,
      f.pp,f.qq,f.rr,f.pq,f.pr,f.qr,u,v,t,h.long_norm,dotProduct_comm q p,
      dotProduct_comm r p,dotProduct_comm r q,dotProduct_comm (long X T j) p,
      dotProduct_comm (long X T j) q,dotProduct_comm (long X T j) r]
  rw [eq,det_diagonal,Fin.prod_univ_four]
  decide

theorem Finish.dot_det (f : Finish X T j p q r) (h : Full X T j)
    (Y : Fin 4 → Row) (s : ∀ i, Signed (Y i)) :
    (dots Y (basis X T j p q r)).det = 8 * (table (fun i => proj X T j p q r (Y i))).det := by
  have eq : dots Y (basis X T j p q r) =
      table (fun i => proj X T j p q r (Y i)) * diagonal (![2,2,2,1] : Fin 4 → ℤ) := by
    ext a b
    rw [Matrix.mul_diagonal]
    fin_cases b <;> norm_num [dots,basis,table,V.row,proj,mul_comm (coeff _ _) 2,
      f.ap.two (s a),f.aq.two (s a),f.ar.two (s a),h.long_height (s a)]
  rw [eq,det_mul,det_diagonal,Fin.prod_univ_four]
  norm_num
  ring

end Panel25
