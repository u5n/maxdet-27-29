import Global29.SchurGeometry
import Global29.SchurWalk

/-!
# The projection to three moments on the paired coordinates
-/
namespace Global29.Schur
open Matrix Exact Upper29
namespace Plan

def P (p : Plan) (z : Vec 27) :=
  ∑ i, (z (p.L i)+z (p.R i))
def S (p : Plan) (z : Vec 27) :=
  ∑ i, ((z (p.L i))^2+(z (p.R i))^2)
def T (p : Plan) (z : Vec 27) :=
  ∑ i, (z (p.L i)+z (p.R i))^2
def prod (p : Plan) (z v : Vec 27) :=
  ∑ i, (z (p.L i)*(7*v (p.L i)+v (p.R i))+z (p.R i)*(v (p.L i)+7*v (p.R i)))
def rest (p : Plan) (z : Vec 27) := List.ofFn (fun i => z (p.H i))
def summary (p : Plan) (z : Vec 27) :=
  p.view (p.rest z) (p.P z) (6*p.S z+p.T z)

theorem self (p : Plan) (z : Vec 27) :
    p.prod z z = 6*p.S z+p.T z := by
  rw [Plan.prod,Plan.S,Plan.T,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem parity (x : ℤ) : 2 ∣ x^2-x := by
  obtain ⟨k,h⟩ : ∃ k, x=2*k ∨ x=2*k+1 := ⟨x/2,by omega⟩
  rcases h with h|h
  · exact ⟨k*(2*k-1),by rw [h];ring⟩
  exact ⟨k*(2*k+1),by rw [h];ring⟩

theorem bounds (p : Plan) (z : Vec 27) :
    -(p.S z) ≤ p.P z ∧ p.P z ≤ p.S z ∧ 2 ∣ p.P z+p.S z ∧
    -(p.T z) ≤ p.P z ∧ p.P z ≤ p.T z ∧ p.T z ≤ 2*p.S z ∧ 2 ∣ p.T z-p.P z := by
  have a := sum_cost (fun i => z (p.L i))
  have b := sum_cost (fun i => z (p.R i))
  have c := sum_cost (fun i => z (p.L i)+z (p.R i))
  refine ⟨?_,?_,?_,c.1,c.2,?_,?_⟩
  · rw [S,P,Finset.sum_add_distrib,Finset.sum_add_distrib]
    linarith only [a.1,b.1]
  · rw [S,P,Finset.sum_add_distrib,Finset.sum_add_distrib]
    linarith only [a.2,b.2]
  · rw [P,S,← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    have l := parity (z (p.L i))
    have r := parity (z (p.R i))
    omega
  · rw [T,S,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (z (p.L i)-z (p.R i))]
  rw [T,P,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun _ _ => parity _

theorem entry_rest (p : Plan) (z : Vec 27) (i : Fin p.n) :
    entry (p.rest z) i = z (p.H i) := by
  simp [Plan.rest,entry,i.isLt]

theorem ky_rest (p : Plan) (z : Vec 27) (i : Fin p.n) :
    p.ky (p.rest z) i = ∑ j, p.k i (j:Fin p.n) * z (p.H j) := by
  unfold ky
  rw [← sparse_lemma (r:=p.n) _ (fun j hj => ite_eq_right (not_lt.mpr hj))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ite_eq_left j.isLt,p.entry_rest,mul_comm]
  rfl

theorem dot_rest (p : Plan) (z v : Vec 27) :
    p.dot (p.rest z) (p.rest v) = ∑ i, z (p.H i) * p.ky (p.rest v) i := by
  simp only [dot,total_fin,entry_rest]

theorem lin_rest (p : Plan) (z : Vec 27) :
    p.lin (p.rest z) = ∑ i, p.pos i * z (p.H i) := by
  simp only [lin,total_fin,entry_rest]
  rfl

end Plan

namespace Data
variable {p : Plan}

theorem accept (h : Data p) (done : p.done = true) (z : Vec 27)
    (fit : (∑ i, toll (z i)) ≤ p.fuel)
    (lo : p.lo*p.W < 1000*(p.summary z).E) (hi : 1000*(p.summary z).E ≤ 28076*p.W)
    (good : p.viable (p.summary z) = true) : p.approve (p.summary z) = true := by
  obtain ⟨low,high,par,a,b,c,e⟩ := p.bounds z
  refine accepted (v:=fun i => z (p.H i)) done h.fuel ?_ low high par a b c e rfl lo hi good
  rw [h.partition] at fit
  have same : ∑ i, (toll (z (p.L i))+toll (z (p.R i))) = 3*p.S z+p.P z := by
    rw [Plan.S,Plan.P,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold toll;ring
  rw [same] at fit
  linarith only [fit]

theorem rid_dot (h : Data p) (z : Vec 27) :
    p.rid ⬝ᵥ z = 2*p.a*p.P z + 48*p.lin (p.rest z) := by
  rw [dotProduct,h.partition,p.lin_rest,Plan.P,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by rw [h.l,h.r];ring
  exact Finset.sum_congr rfl fun _ _ => by rw [h.h];ring

theorem block_l (h : Data p) (z : Vec 27) (i : Fin p.m) :
    (p.blocks *ᵥ z) (p.L i) = p.a*p.b*(7*z (p.L i)+z (p.R i)) := by
  rw [Matrix.mulVec,dotProduct,h.partition]
  simp [h.lh,h.ll,h.lr,ite_mul,Finset.sum_add_distrib]
  ring

theorem block_r (h : Data p) (z : Vec 27) (i : Fin p.m) :
    (p.blocks *ᵥ z) (p.R i) = p.a*p.b*(z (p.L i)+7*z (p.R i)) := by
  rw [Matrix.mulVec,dotProduct,h.partition]
  simp [h.rh,h.rl,h.rr,ite_mul,Finset.sum_add_distrib]
  ring

theorem block_h (h : Data p) (z : Vec 27) (i : Fin p.n) :
    (p.blocks *ᵥ z) (p.H i) = 192*p.b*p.ky (p.rest z) i := by
  have u (j : Fin p.m) : p.blocks (p.H i) (p.L j) = 0 := by rw [h.symmetry,h.lh]
  have v (j : Fin p.m) : p.blocks (p.H i) (p.R j) = 0 := by rw [h.symmetry,h.rh]
  rw [Matrix.mulVec,dotProduct,h.partition,p.ky_rest,Finset.mul_sum]
  simp only [u,v,zero_mul,add_zero,Finset.sum_const_zero,zero_add,h.hh,mul_assoc]

theorem block_dot (h : Data p) (z v : Vec 27) :
    z ⬝ᵥ (p.blocks *ᵥ v) = p.a*p.b*p.prod z v + 192*p.b*p.dot (p.rest z) (p.rest v) := by
  rw [dotProduct,h.partition,Plan.prod,p.dot_rest,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by rw [h.block_l,h.block_r];ring
  exact Finset.sum_congr rfl fun _ _ => by rw [h.block_h];ring

#print axioms block_dot
#print axioms accept
end Data
end Global29.Schur
