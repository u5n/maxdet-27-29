import Global29.ColumnPack

/-! Grouping the 27 rows into at most eight classes, and orienting each
column by its aggregate on the first, singleton class. -/
namespace Global29.Column
open Upper29 Matrix Exact

abbrev YMat := Matrix (Fin 27) (Fin 29) ℤ
abbrev TMat := Matrix (Fin 8) (Fin 29) ℤ
abbrev J := Fin 29

def Binary (Y : YMat) := ∀ i j, Y i j=1 ∨ Y i j= -1

namespace Core

def F (a : Core) : Matrix (Fin 27) (Fin 8) ℤ :=
  Matrix.of (fun i j => a.coord j i)

def β (a : Core) : Sq 8 := Matrix.of (fun i j => a.B i j)

def inverse (a : Core) : Sq 27 :=
  (a.q:ℤ) • (1 : Sq 27) - a.F * a.β * a.Fᵀ

structure Good (a : Core) : Prop where
  det : (a.g.mat 27).det = (a.sf:ℤ) * a.square^2
  pos : 0 < a.q
  sf : 0 < a.sf
  square : 0 < a.square
  first : a.size 0 = 1
  count : ∀ i : Fin 8, (∑ j, a.F j i) = (a.size i:ℤ)
  small : ∀ i : Fin 8, a.size i ≤ 27
  solve : a.inverse * a.g.mat 27 = (28*(a.q:ℤ)) • (1 : Sq 27)

def cls (a : Core) (i : Fin 27) : Fin 8 := ⟨a.group i, Nat.mod_lt _ (by decide)⟩

theorem F_apply (a : Core) (k i) : a.F k i = if a.cls k=i then 1 else 0 := by
  simp [F,coord,cls,Fin.ext_iff]

theorem inverse_eq (a : Core) (i j : Fin 27) : a.inverse i j = a.K i j := by
  rw [inverse,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp only [Matrix.mul_apply,transpose_apply,F_apply,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp [β,K,j.isLt,Fin.val_inj,cls]

theorem good {a : Core} (ok : a.legal = true) : a.Good := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,every_iff] at ok
  obtain ⟨⟨⟨⟨pages,det⟩,pos,sf,square,one⟩,sizes⟩,test⟩ := ok
  refine ⟨(Page.verified pages).det.trans det,pos,sf,square,one,?_,?_,?_⟩
  · intro i
    simpa only [total_fin,F,Matrix.of_apply] using (sizes i i.isLt).1
  · exact fun i => (sizes i i.isLt).2
  ext i j
  have bound (k) (hk : 27 ≤ k) : a.K i k=0 := ite_eq_right (not_lt.mpr hk)
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp_rw [inverse_eq]
  rw [show (∑ k : Fin 27, a.K i k * a.g.mat 27 k j) =
      a.g.cross (a.K i) (total (a.K i) 27) j from a.g.rule j bound,test i i.isLt j j.isLt]
  simp [Fin.val_inj,mul_ite]

def aggregate (a : Core) (Y : YMat) : TMat := a.Fᵀ * Y

def flip (a : Core) (Y : YMat) : YMat :=
  Matrix.of fun i j => if a.aggregate Y 0 j < 0 then -Y i j else Y i j

structure Frame (a : Core) (Y : YMat) : Prop where
  sign : Binary Y
  gram : Y * Yᵀ = a.g.mat 27
  orient : ∀ j, 0 ≤ a.aggregate Y 0 j

variable {a : Core} {Y : YMat}

theorem orient (sign : Binary Y) (eq : Y * Yᵀ = a.g.mat 27) : a.Frame (a.flip Y) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [flip,Matrix.of_apply]
    rcases sign i j with h|h <;> rw [h] <;> split <;> norm_num
  · rw [← eq]
    ext i k
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [flip,Matrix.of_apply,Matrix.transpose_apply]
    split <;> ring
  intro j
  by_cases h : a.aggregate Y 0 j < 0
  · have neg : a.aggregate (a.flip Y) 0 j = -a.aggregate Y 0 j := by
      change (a.Fᵀ*a.flip Y) 0 j = -(a.Fᵀ*Y) 0 j
      simp [Matrix.mul_apply,flip,h,Finset.sum_neg_distrib]
    omega
  have same : a.aggregate (a.flip Y) 0 j = a.aggregate Y 0 j := by
    change (a.Fᵀ*a.flip Y) 0 j = (a.Fᵀ*Y) 0 j
    simp [Matrix.mul_apply,flip,h]
  omega

def encode (a : Core) (Y : YMat) (j : J) (i : ℕ) :=
  if h : i<8 then (32+a.aggregate Y ⟨i,h⟩ j).toNat else 32

def code (a : Core) (Y : YMat) (j : J) := Short.low (a.encode Y j) 8

theorem Frame.exist_digit (h : a.Frame Y) (g : a.Good) (j : J) (i : Fin 8) :
    ∃ t : ℕ, t ≤ a.limit i ∧ a.aggregate Y i j=(a.size i:ℤ)-2*t := by
  let f : Fin 27 → ℤ := fun k => if Y k j=1 then 0 else a.F k i
  have le (k) : 0 ≤ f k ∧ f k ≤ a.F k i := by
    have : 0 ≤ a.F k i := by rw [F_apply];split <;> decide
    unfold f
    split <;> omega
  let u := ∑ k, f k
  have lo : 0 ≤ u := Finset.sum_nonneg fun k _ => (le k).1
  have hi : u ≤ (a.size i:ℤ) := by
    rw [← g.count]
    exact Finset.sum_le_sum fun k _ => (le k).2
  have eq : a.aggregate Y i j=(a.size i:ℤ)-2*u := by
    rw [aggregate,Matrix.mul_apply,← g.count]
    unfold u
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases h.sign k j with t|t <;> simp [f,t]
    ring
  refine ⟨u.toNat,?_,by omega⟩
  rw [limit]
  split
  next e =>
    have e' : i=0 := Fin.ext e
    subst i
    have s : a.size (0:Fin 8) = 1 := g.first
    have := h.orient j
    omega
  omega

theorem Frame.digit_data (h : a.Frame Y) (g : a.Good) (j : J) (i : ℕ) (hi : i<8) :
    (a.encode Y j i:ℤ)=32+a.aggregate Y ⟨i,hi⟩ j ∧ a.encode Y j i ≤ 1099511627776 := by
  obtain ⟨t,b,e⟩ := h.exist_digit g j ⟨i,hi⟩
  have k := g.small ⟨i,hi⟩
  rw [encode,dite_eq_left hi]
  simp only [limit] at b
  change a.aggregate Y ⟨i,hi⟩ j=(a.size i:ℤ)-2*t at e
  change a.size i≤27 at k
  split at b <;> omega

theorem Frame.bounded (h : a.Frame Y) (g : a.Good) (j : J) : bounded (a.code Y j) :=
  ⟨a.encode Y j,rfl,fun i hi => (h.digit_data g j i hi).2⟩

theorem Frame.digit_eq (h : a.Frame Y) (g : a.Good) (j : J) (i : Fin 8) :
    digit (a.code Y j) i = a.aggregate Y i j := by
  rw [code,digit_low (fun k hk => (h.digit_data g j k hk).2) i i.isLt,
    (h.digit_data g j i i.isLt).1]
  ring

theorem Frame.member (h : a.Frame Y) (g : a.Good) (j : J) :
    a.code Y j ∈ a.words 8 := by
  have aux (n : ℕ) (hn : n≤8) : Short.low (a.encode Y j) n ∈ a.words n := by
    induction n with
    | zero => simp [Short.low,words]
    | succ n ih =>
      obtain ⟨t,b,e⟩ := h.exist_digit g j ⟨n,hn⟩
      rw [words,List.mem_flatMap,Short.low]
      refine ⟨_,ih (by omega), List.mem_map.mpr ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le b),?_⟩⟩
      have d := (h.digit_data g j n hn).1
      have : 32+a.size n-2*t=a.encode Y j n := by
        change a.aggregate Y ⟨n,hn⟩ j=(a.size n:ℤ)-2*t at e
        omega
      rw [this]
  exact aux 8 le_rfl

end Core
end Global29.Column
