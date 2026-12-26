import Order29.Panel.Table

/-!
# The unique exceptional pair

The case with no full column has a distinguished pair of columns with
sums 3 and 15 and scalar product 3. The two competing negative cases are
excluded by summing a per-column affine inequality, without enumerating
panels or assuming that the columns have prescribed multiplicities.
-/
namespace Exact.DoublePanel
open Matrix hiding col
open Exact.Panel (col inner)
variable {X : Sq 29} {T : SetN 29} {i j k l : I}

theorem Data.no_cost (h : Data X T) (j : I)
    (all : ∀ k, k ≠ j → inner X T j k = -1) : col X T j ^ 2 = 1 := by
  have e := h.rest j
  rw [Finset.sum_eq_zero (fun k hk => by rw [all k (Finset.mem_erase.mp hk).1]; decide)] at e
  omega

theorem Data.nontrivial (h : Data X T) (nf : ∀ i, col X T i ≠ 27) (j : I) :
    ∃ k, k ≠ j ∧ inner X T j k ≠ -1 := by
  by_contra! all
  have unit : col X T j = -1 := by
    by_contra bad
    have := (h.col_digit j).exception bad
    rw [h.no_cost j all] at this
    contradiction
  have each (k l : I) (ne : l ≠ k) : inner X T k l = -1 := by
    by_cases nk : k = j
    · subst k; exact all l ne
    by_cases nl : l = j
    · subst l; rw [sym];exact all k nk
    have u := h.compatible nk nl (Ne.symm ne)
    rw [all k nk,all l nl,unit] at u
    exact unit_table _ ((h.col_digit k).short_mem (nf k)) _ ((h.col_digit l).short_mem (nf l))
      _ (h.inner_digit k l).mem u
  have e := h.mass
  norm_num [fun k => h.no_cost k (each k)] at e

def Negative (b t : ℤ) := (b = -13 ∧ t = 3) ∨ (b = 19 ∧ t = -5)

theorem Data.expensive (h : Data X T) (nf : ∀ i, col X T i ≠ 27)
    (best : Least X T j) (nk : k ≠ j) (a : col X T j = -5)
    (p : Negative (col X T k) (inner X T j k)) (l : I) :
    col X T l = -5 ∨ 121 ≤ col X T l ^ 2 := by
  have e := best l
  rw [a] at e
  have c : col X T l ≠ 7 ∧ col X T l ≠ -9 := by
    by_contra! bad
    have nl : l ≠ j := by rintro rfl; omega
    have kl : k ≠ l := by rintro rfl;rcases p with u|u <;> omega
    have u : inner X T j l = -1 := by
      by_contra nt
      have g := h.exception nf best (by rw [a];unfold Short;omega) nl nt
      unfold Exceptional at g
      omega
    have g := h.compatible nk nl kl
    rw [a,u] at g
    have z := negative_table _ (show col X T l ∈ ([7,-9] : List ℤ) by simp;omega)
      _ (h.inner_digit k l).mem
    rcases p with ⟨b,t⟩|⟨b,t⟩
    · rw [b,t] at g;exact z.1 g
    · rw [b,t] at g;exact z.2 g
  have d := h.col_digit l
  unfold Digit at d
  have split : col X T l ≤ -11 ∨ col X T l = -5 ∨ col X T l = -1 ∨
      col X T l = 3 ∨ 11 ≤ col X T l := by omega
  rcases split with v|v|v|v|v
  · right;nlinarith only [v]
  · left;exact v
  · rw [v] at e;contradiction
  · rw [v] at e;contradiction
  · right;nlinarith only [v]

theorem Data.expense (h : Data X T) (nf : ∀ i, col X T i ≠ 27)
    (best : Least X T j) (nk : k ≠ j) (a : col X T j = -5)
    (p : Negative (col X T k) (inner X T j k)) (nl : l ≠ k) :
    121 ≤ (if col X T k = -13 then 12 else 4) *
      (inner X T k l ^ 2 - 1) + col X T l ^ 2 := by
  rcases h.expensive nf best nk a p l with c|c
  · have same : inner X T k l = inner X T j k := by
      rw [sym X T k l]
      by_cases jl : j=l
      · rw [jl]
      have u : inner X T j l = -1 := by
        by_contra nt
        have g := h.exception nf best (by rw [a];unfold Short;omega) (Ne.symm jl) nt
        unfold Exceptional at g
        omega
      have e := h.tied jl (a.trans c.symm) u k
      rw [off (Ne.symm nk),off nl,a,c] at e
      linarith only [e]
    rcases p with ⟨b,t⟩|⟨b,t⟩ <;> rw [same,b,t,c] <;> decide
  have d := (h.inner_digit k l).cost
  split <;> linarith only [d,c]

theorem Data.exclude_negative (h : Data X T) (nf : ∀ i, col X T i ≠ 27)
    (best : Least X T j) (nk : k ≠ j) (a : col X T j = -5)
    (p : Negative (col X T k) (inner X T j k)) : False := by
  have e := Finset.sum_le_sum (s:=others k) (fun l hl =>
    h.expense nf best nk a p (Finset.mem_erase.mp hl).1)
  rw [Finset.sum_const,others_card,nsmul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,h.rest,h.normal_mass] at e
  rcases p with ⟨b,_⟩|⟨b,_⟩ <;> norm_num [b] at e

structure Special (X : Sq 29) (T : SetN 29) (j k : I) : Prop extends Data X T where
  nf : ∀ i, col X T i ≠ 27
  ne : k ≠ j
  first_sum : col X T j = 3
  second_sum : col X T k = 15
  pivot_ip : inner X T j k = 3

theorem Data.special (h : Data X T) (nf : ∀ i, col X T i ≠ 27) :
    ∃ j k, Special X T j k := by
  obtain ⟨j,best,short⟩ := h.pivot
  obtain ⟨k,nk,nt⟩ := h.nontrivial nf j
  rcases h.exception nf best short nk nt with ⟨a,b,t⟩|⟨a,p⟩
  · exact ⟨j,k,h,nf,nk,a,b,t⟩
  exact (h.exclude_negative nf best nk a p).elim

theorem Special.ordinary (h : Special X T j k) (nj : l ≠ j) (nk : l ≠ k) :
    inner X T j l = -1 := by
  have e := h.rest j
  have mem : k ∈ others j := by simp [others,h.ne]
  rw [← Finset.add_sum_erase _ _ mem,h.pivot_ip,h.first_sum] at e
  have b := Finset.single_le_sum (s:=(others j).erase k)
    (f:=fun u => inner X T j u ^ 2 - 1)
    (fun u _ => sub_nonneg.mpr (h.inner_digit j u).cost)
    (show l ∈ (others j).erase k by simp [others,nj,nk])
  by_contra bad
  have := (h.inner_digit j l).exception bad
  linarith only [e,b,this]

end Exact.DoublePanel
