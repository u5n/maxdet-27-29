import Global29.SchurBound
import Upper29.Algebra

/-!
# A scaled inverse given as diagonal blocks minus a rank-one matrix

A certificate supplies the entire inverse as integers. All equations,
including the matching decomposition and the scale of each block, are
independently checked against the actual placed matrix.
-/
namespace Global29.Schur
open Matrix Exact Upper29 Upper29.Cover

namespace Plan

def mat (p : Plan) : Sq 27 := Matrix.of fun i j => p.u i j
def rid (p : Plan) : Vec 27 := fun i => entry p.r i
def blocks (p : Plan) : Sq 27 := Matrix.of fun i j => p.v i j

def L (p : Plan) (i : Fin p.m) : Fin 27 := ⟨p.lft i % 27,Nat.mod_lt _ (by decide)⟩
def R (p : Plan) (i : Fin p.m) : Fin 27 := ⟨p.rgt i % 27,Nat.mod_lt _ (by decide)⟩
def H (p : Plan) (j : Fin p.n) : Fin 27 := ⟨p.ex j % 27,Nat.mod_lt _ (by decide)⟩
def pos (p : Plan) (i : Fin p.n) := entry p.t i
def slots (p : Plan) : Fin p.m ⊕ Fin p.m ⊕ Fin p.n → Fin 27 :=
  Sum.elim p.L (Sum.elim p.R p.H)
end Plan

structure Data (p : Plan) : Prop where
  fuel : p.fuel ≤ 19
  m : 0 < p.m
  q : p.q+2*p.m ≤ 27
  size : p.m+p.m+p.n = 27
  a : 0 < p.a
  b : 0 < p.b
  low : 26105 ≤ p.lo
  enough_peak : p.lo*p.W ≤ 1000*p.peak
  limit : p.lo*p.peak*p.D ≤ 1000*goal*p.W
  cross : (28076^2-8000^2)*p.D ≤ 1000000*goal
  cap : (29000-p.lo)*2268 ≤ 972000 + 288000*((p.fuel:ℤ)+1) ∨ 26941 ≤ p.lo ∧ 11 ≤ p.fuel
  enough : 1000*p.W ≤ 28076*p.u p.q p.q
  norm : 48*p.a*((∑ i, p.rid i) + 48*p.a) = p.W
  rows : ∀ i, (∑ j, p.mat i j) = 48*p.a*p.rid i
  narrow : Narrow (p.g.mat 27)
  sym : p.matᵀ = p.mat
  product : p.mat * p.g.mat 27 = p.W • (1 : Sq 27)
  l : ∀ i, p.rid (p.L i) = 2*p.a
  r : ∀ i, p.rid (p.R i) = 2*p.a
  h : ∀ i, p.rid (p.H i) = 48*p.pos i
  ll : ∀ i j, p.blocks (p.L i) (p.L j) = if i=j then 7*p.a*p.b else 0
  lr : ∀ i j, p.blocks (p.L i) (p.R j) = if i=j then p.a*p.b else 0
  rl : ∀ i j, p.blocks (p.R i) (p.L j) = if i=j then p.a*p.b else 0
  rr : ∀ i j, p.blocks (p.R i) (p.R j) = if i=j then 7*p.a*p.b else 0
  lh : ∀ i j, p.blocks (p.L i) (p.H j) = 0
  rh : ∀ i j, p.blocks (p.R i) (p.H j) = 0
  hh : ∀ i j, p.blocks (p.H i) (p.H j) = 192*p.b*p.k i j

namespace Data
variable {p : Plan}

private theorem indices (hq : p.q+2*p.m ≤ 27) (size : p.m+p.m+p.n=27) :
    (∀ i, (p.L i).val = p.lft i) ∧ (∀ i, (p.R i).val = p.rgt i) ∧
    (∀ i, (p.H i).val = p.ex i) := by
  refine ⟨fun i => Nat.mod_eq_of_lt ?_,fun i => Nat.mod_eq_of_lt ?_,fun i => Nat.mod_eq_of_lt ?_⟩
  · unfold Plan.lft;omega
  · unfold Plan.rgt;omega
  unfold Plan.ex
  split <;> omega

theorem from_checked (h : p.geometry = true) : Data p := by
  simp only [Plan.geometry,Bool.and_eq_true,decide_eq_true_eq,every_iff,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨fuel,m,q,size,a,b,_,low,ep,limit,cross,cap,enough⟩,norm⟩,rows⟩,pairs⟩,rest⟩ := h
  obtain ⟨l,r,u⟩ := indices q size
  refine ⟨fuel,m,q,size,a,b,low,ep,limit,cross,cap,enough,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [total_fin] at norm
    exact norm
  · intro i
    have e := (rows _ i.isLt).1.1
    rw [total_fin] at e
    exact e
  · intro i
    have e := (rows _ i.isLt).1.2
    rw [total_fin] at e
    simp only [Int.natCast_natAbs] at e
    exact e
  · ext i j
    exact ((rows _ j.isLt).2 _ i.isLt).1
  · ext i j
    change ((fun k : Fin 27 => p.u i k) ᵥ* p.g.mat 27) j = _
    rw [Raw.rule p.g j (show ∀ k, 27 ≤ k → p.u i k = 0 from fun k hk =>
        ite_eq_right (not_lt.mpr hk)),((rows _ i.isLt).2 _ j.isLt).2]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero,
      Fin.val_inj]
  · intro i
    simp only [Plan.rid,l]
    exact (pairs _ i.isLt).1.1.1
  · intro i
    simp only [Plan.rid,r]
    exact (pairs _ i.isLt).1.1.2
  · intro i
    simp only [Plan.rid,u]
    exact (rest _ i.isLt).1
  · intro i j
    simp only [Plan.blocks,Matrix.of_apply,l,← Fin.val_inj]
    exact ((pairs _ i.isLt).1.2 _ j.isLt).1.1.1
  · intro i j
    simp only [Plan.blocks,Matrix.of_apply,l,r,← Fin.val_inj]
    exact ((pairs _ i.isLt).1.2 _ j.isLt).1.1.2
  · intro i j
    simp only [Plan.blocks,Matrix.of_apply,l,r,← Fin.val_inj]
    exact ((pairs _ i.isLt).1.2 _ j.isLt).1.2
  · intro i j
    simp only [Plan.blocks,Matrix.of_apply,r,← Fin.val_inj]
    exact ((pairs _ i.isLt).1.2 _ j.isLt).2
  · intro i j
    simp only [Plan.blocks,Matrix.of_apply,l,u]
    exact ((pairs _ i.isLt).2 _ j.isLt).1
  · intro i j
    simp only [Plan.blocks,Matrix.of_apply,r,u]
    exact ((pairs _ i.isLt).2 _ j.isLt).2
  intro i j
  simp only [Plan.blocks,Matrix.of_apply,u]
  exact (rest _ i.isLt).2 _ j.isLt

theorem scale (h : Data p) : 0 < p.W :=
  mul_pos (mul_pos (by decide) h.a) h.b

theorem symmetry (h : Data p) (i j : Fin 27) :
    p.blocks i j = p.blocks j i := by
  change p.mat i j + p.rid i*p.rid j = p.mat j i + p.rid j*p.rid i
  rw [show p.mat i j = p.mat j i from congrArg (fun M : Sq 27 => M j i) h.sym,mul_comm]

theorem inv (h : Data p) (sy : (p.g.mat 27)ᵀ=p.g.mat 27) :
    p.g.mat 27 * p.mat = p.W • (1 : Sq 27) := by
  have e := congrArg transpose h.product
  rw [transpose_mul,h.sym,sy,transpose_smul,transpose_one] at e
  exact e

theorem partition (h : Data p) (f : Vec 27) :
    (∑ i, f i) = (∑ i, (f (p.L i)+f (p.R i))) + ∑ j, f (p.H j) := by
  obtain ⟨l,r,u⟩ := indices h.q h.size
  have inj : Function.Injective p.slots := by
    rintro (i|i|i) (j|j|j) eq <;>
      have e := congrArg Fin.val eq <;>
      simp only [Plan.slots,Sum.elim_inl,Sum.elim_inr,l,r,u,
        Plan.lft,Plan.rgt,Plan.ex] at e
    all_goals try simp only [Sum.inl.injEq,Sum.inr.injEq,← Fin.val_inj]
    all_goals try split_ifs at e
    all_goals omega
  have bij : Function.Bijective p.slots :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj,by simp only [Fintype.card_sum,Fintype.card_fin,← add_assoc,h.size]⟩
  let e := Equiv.ofBijective p.slots bij
  rw [← e.sum_comp f,Fintype.sum_sum_type,Fintype.sum_sum_type,Finset.sum_add_distrib,add_assoc]
  rfl

#print axioms from_checked
#print axioms partition
end Data
end Global29.Schur
