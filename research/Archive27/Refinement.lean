import Archive27.Twin
import Archive27.Distinct

/-!
# The 31 possible marked corners

Add two bits to the corner code. They record the existence of a row or
column with sum -17. The marks are invariant under signed permutations
between matrices in normal form. They indicate exactly the extra
information needed for the complete pair of line-sum distributions.
-/
namespace Archive27.Contrast.Corner
open Matrix
open Exact (Sq)
open Blocks

abbrev Code := ℕ × ℕ × ℕ
abbrev Spec := Code × Bool × Bool

def describe (Y : Sq 27) : Spec := (code Y,mark Y,mark Yᵀ)

def valid (c : Code) (a b : Bool) : Bool :=
  let d := c.1+c.2.1+c.2.2
  decide ((a = true → c.2.1 = 0 ∧ 3 ≤ d ∧ d ≤ 5) ∧
    (b = true → c.1 = 0 ∧ 3 ≤ d ∧ d ≤ 5) ∧
    (d = 5 → a = true → b = true → False))

def bits : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def profiles : List Spec := types.flatMap fun c =>
  (bits.filter (fun t => valid c t.1 t.2)).map (fun t => (c,t))

theorem thirty_one : profiles.length = 31 ∧ profiles.Nodup := by decide +kernel

theorem profile_mem {c : Code} {a b : Bool} :
    (c,a,b) ∈ profiles ↔ c ∈ types ∧ valid c a b = true := by
  rw [profiles,List.mem_flatMap]
  constructor
  · rintro ⟨v,hv,mem⟩
    obtain ⟨t,ok,e⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at e
    rw [e.1,e.2] at ok
    exact ⟨e.1 ▸ hv,(List.mem_filter.mp ok).2⟩
  · rintro ⟨hc,v⟩
    exact ⟨c,hc,List.mem_map.mpr ⟨(a,b),List.mem_filter.mpr
      ⟨by cases a <;> cases b <;> decide,v⟩,rfl⟩⟩

theorem plain_mem {c : Code} (hc : c ∈ types) : (c,false,false) ∈ profiles :=
  profile_mem.mpr ⟨hc,by simp [valid]⟩

variable {Y Z : Sq 27} {o p : Bool}

theorem amount_transpose (m : Model Y o) (b : Bool) :
    amount Y (tag b) = amount Yᵀ (tag (!b)) := by
  have hp (e : Edge Y) : color e = tag b ↔ color (flip Y e) = tag (!b) := by
    rw [color_tag m,color_tag m.transpose]
    cases b <;> rfl
  exact Fintype.card_congr (Equiv.subtypeEquiv (flip Y) hp)

theorem admissible (m : Model Y o) : describe Y ∈ profiles := by
  apply profile_mem.mpr
  refine ⟨classified m,?_⟩
  unfold valid
  simp only [code,Corner.total,decide_eq_true_eq]
  refine ⟨?_,?_,incompatible m⟩
  · intro e
    obtain ⟨i,h⟩ := (marked m).mp e
    exact ⟨h.single,h.interval⟩
  intro e
  obtain ⟨j,h⟩ := (marked m.transpose).mp e
  have a : amount Y 1 = amount Yᵀ 2 := amount_transpose m false
  have v := h.interval
  rw [defects_transpose] at v
  exact ⟨a.trans h.single,v⟩

private theorem mark_permutation (r s : Equiv.Perm Index)
    (e : ∀ i j, Y i j = Z (r i) (s j)) : mark Y = mark Z := by
  have t (i : Index) : line Y i = line Z (r i) := by
    simp only [line,e]
    exact Equiv.sum_comp s (fun j => Z (r i) j)
  have h : (∃ i, line Y i = -17) ↔ (∃ i, line Z i = -17) := by
    constructor
    · rintro ⟨i,v⟩
      exact ⟨r i,(t i).symm.trans v⟩
    rintro ⟨j,v⟩
    exact ⟨r.symm j,by rw [t,r.apply_symm_apply,v]⟩
  simp only [mark,h]

theorem stable (m : Model Y o) (n : Model Z p) (eq : SignedEquivalent Y Z) :
    describe Y = describe Z := by
  obtain ⟨r,s,_,_,e⟩ := rigid m n eq
  exact Prod.ext (signed_invariant m n eq)
    (Prod.ext (mark_permutation r s e)
      (mark_permutation (Y:=Yᵀ) (Z:=Zᵀ) s r (fun i j => e j i)))

#print axioms thirty_one
#print axioms admissible
#print axioms stable

end Archive27.Contrast.Corner
