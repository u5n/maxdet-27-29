import Panel25.Coordinates

/-!
# Reconstruction and the exact sum of squares
-/

namespace Panel25
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {i j k : I} {p q r x : Row}

theorem Full.act (h : Full X T j)
    (z : p j = 0) (pn : ∀ i ∈ T, X i ⬝ᵥ p = 0) (k : I) :
    D X T j k ⬝ᵥ p = 28 * p k := by
  rw [h.action,Finset.sum_eq_zero (fun i hi => by rw [pn _ hi,z,sub_zero,mul_zero]),sub_zero]

theorem dot_zero (u : Row) (h : u ⬝ᵥ u = 0) : u = 0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (s:=Finset.univ) (f:=fun k => u k * u k) (fun k _ => mul_self_nonneg (u k))).mp h
      i (Finset.mem_univ _)
  exact (mul_eq_zero.mp hi).elim id id

namespace Finish

theorem expansion (f : Finish X T j p q r) (h : Full X T j) (hk : k ≠ j) :
    D X T j k = (p k) • p + (q k) • q + (r k) • r := by
  let d := D X T j k
  have nd : d ⬝ᵥ d = 84 := h.norm hk
  have dp : d ⬝ᵥ p = 28*p k := h.act f.zp f.xp k
  have dq : d ⬝ᵥ q = 28*q k := h.act f.zq f.xq k
  have dr : d ⬝ᵥ r = 28*r k := h.act f.zr f.xr k
  have pd := (dotProduct_comm p d).trans dp
  have qd := (dotProduct_comm q d).trans dq
  have rd := (dotProduct_comm r d).trans dr
  have qp := (dotProduct_comm q p).trans f.pq
  have rp := (dotProduct_comm r p).trans f.pr
  have rq := (dotProduct_comm r q).trans f.qr
  apply sub_eq_zero.mp
  apply dot_zero
  change (d - _) ⬝ᵥ (d - _) = 0
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,nd,dp,dq,dr,pd,qd,rd,
    f.pp,f.qq,f.rr,f.pq,f.pr,f.qr,qp,rp,rq]
  linear_combination (-28) * (pm_sq (f.sp k hk)) +
    (-28) * (pm_sq (f.sq k hk)) + (-28) * (pm_sq (f.sr k hk))

theorem recover (f : Finish X T j p q r) (h : Full X T j) (s : Signed x)
    (hk : k ≠ j) :
    14 * x k = p k * coeff p x + q k * coeff q x + r k * coeff r x +
      ∑ i ∈ T, X i k * z X j x i := by
  have e := h.action k x
  rw [f.expansion h hk,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,dotProduct_comm p x,dotProduct_comm q x,dotProduct_comm r x,
    ← f.ap.two s,← f.aq.two s,← f.ar.two s] at e
  have q : ∑ i ∈ T, X i k * (X i ⬝ᵥ x - x j) = 2 * ∑ i ∈ T, X i k * z X j x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [← h.two_z s hi];ring
  rw [q] at e
  simp only [smul_eq_mul] at e
  linarith only [e]

theorem vector (f : Finish X T j p q r) (h : Full X T j) (s : Signed x) :
    (14:ℤ) • cut j x =
      coeff p x • p + coeff q x • q + coeff r x • r + ∑ i ∈ T, z X j x i • cut j (X i) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [cut,Finset.sum_apply,f.zp,f.zq,f.zr]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Finset.sum_apply,cut,ite_eq_right hk]
  simpa only [mul_comm] using f.recover h s hk

theorem energy (f : Finish X T j p q r) (h : Full X T j) (s : Signed x) :
    ∑ i ∈ T, z X j x i * z X j x i = Box.energy (coeff p x) (coeff q x) (coeff r x) := by
  have e := congrArg (fun v => x ⬝ᵥ v) (f.vector h s)
  have norm : x ⬝ᵥ cut j x = 28 := by
    have eq (i : I) : x i * cut j x i = 1 - if i=j then 1 else (0:ℤ) := by
      by_cases k : i=j
      · subst i;simp [cut]
      simp [cut,k,pm_sq (s i)]
    simp [dotProduct,eq,Finset.sum_sub_distrib,I]
  have g (i : I) : x ⬝ᵥ cut j (X i) = 2*z X j x i := ((h.arm i).two s).symm
  simp only [dotProduct_add,dotProduct_sum,dotProduct_smul,smul_eq_mul,norm,
    ← f.ap.two s,← f.aq.two s,← f.ar.two s,g] at e
  have eq (i : I) : z X j x i * (2*z X j x i) = 2 * (z X j x i * z X j x i) := by ring
  simp only [eq,← Finset.mul_sum] at e
  unfold Box.energy
  linarith only [e]

end Finish
end Panel25
