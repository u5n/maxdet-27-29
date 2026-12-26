import Panel25.First
import Panel26.Full

/-!
# Completing 25 orthogonal sign rows of length 28

Append the first missing row to the selected panel and restore the
constant coordinate. The 26-row completion yields two disjoint
weight-14 vectors. Their sum and difference finish the construction.
-/

namespace Panel25
open Exact Matrix Finset Panel26
variable {X : Sq 29} {T : SetN 29} {i j : I} {p : Row}

private def fill (j : I) (p : Row) : Row :=
  fun k => p k + if k=j then 1 else 0

private theorem fill_dot (j : I) (p v : Row) :
    fill j p ⬝ᵥ v = p ⬝ᵥ v + v j := by
  simp only [dotProduct,fill,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

private theorem add_row (h : Full X T j) (sp : ∀ i, i ≠ j → PM (p i))
    (zp : p j = 0) (xp : ∀ i ∈ T, X i ⬝ᵥ p = 0) :
    ∃ Y : Sq 29, ∃ S : SetN 29, ∃ a : I, a ∈ S ∧ Y a = fill j p ∧
      T ⊆ S ∧ (∀ i ∈ T, Y i = X i) ∧ Panel26.Complement.Data Y S j := by
  have gt : 0 < Tᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,h.size];decide
  obtain ⟨a,ha⟩ := Finset.card_pos.mp gt
  have fresh := Finset.mem_compl.mp ha
  let Y : Sq 29 := Matrix.of fun i k => if i=a then fill j p k else X i k
  have new : Y a = fill j p := by funext k;simp [Y]
  have old (i : I) (hi : i ∈ T) : Y i = X i := by
    have ne : i ≠ a := fun e => fresh (e ▸ hi)
    funext k
    simp [Y,ne]
  have special : fill j p j = 1 := by simp [fill,zp]
  have unit (i) (hi : i ∈ T) : X i ⬝ᵥ fill j p = 1 := by
    rw [dotProduct_comm,fill_dot,dotProduct_comm,xp i hi,h.column i hi,zero_add]
  refine ⟨Y,insert a T,a,Finset.mem_insert_self _ _,new,Finset.subset_insert _ _,old,
    ?_,?_,?_,?_⟩
  · intro i k
    by_cases ne : i=a
    · subst i
      rw [new]
      by_cases q : k=j
      · subst k;exact .inl special
      simpa [fill,q,PM] using sp k q
    simp only [Y,Matrix.of_apply,ite_eq_right ne]
    exact h.signs i k
  · rw [Finset.card_insert_of_notMem fresh,h.size]
  · intro i hi l hl ne
    change Y i ⬝ᵥ Y l = 1
    rcases Finset.mem_insert.mp hi with rfl|hi'
    · have hl' := (Finset.mem_insert.mp hl).resolve_left ne.symm
      rw [new,old _ hl',dotProduct_comm]
      exact unit l hl'
    rcases Finset.mem_insert.mp hl with rfl|hl'
    · rw [old _ hi',new]
      exact unit i hi'
    rw [old _ hi',old _ hl']
    exact h.plain i hi' l hl' ne
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rw [new,special]
  rw [old _ hi,h.column _ hi]

theorem Full.complete (h : Full X T j) : ∃ p q r : Row, Finish X T j p q r := by
  obtain ⟨p,sp,zp,xp,pp⟩ := h.first
  obtain ⟨Y,S,a,ha,new,sub,old,h'⟩ := add_row h sp zp xp
  obtain ⟨u,v,_,f⟩ := Panel26.full h'.signs h'.size h'.plain h'.column
  have pu := f.ker_p a ha
  have pv := f.ker_q a ha
  rw [new,fill_dot,f.zero_p,add_zero] at pu
  rw [new,fill_dot,f.zero_q,add_zero] at pv
  have uv : v ⬝ᵥ u = 0 := by rw [dotProduct_comm,f.pq]
  refine ⟨p,u+v,u-v,sp,?_,?_,zp,?_,?_,xp,?_,?_,pp,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases f.partition i hi with ⟨g,z⟩|⟨z,g⟩
    · simpa [z] using g
    simpa [z] using g
  · intro i hi
    rcases f.partition i hi with ⟨g,z⟩|⟨z,g⟩
    · simpa [z] using g
    rcases g with b|b <;> simp [PM,z,b]
  · simp [f.zero_p,f.zero_q]
  · simp [f.zero_p,f.zero_q]
  · intro i hi
    rw [← old i hi,dotProduct_add,f.ker_p i (sub hi),f.ker_q i (sub hi),add_zero]
  · intro i hi
    rw [← old i hi,dotProduct_sub,f.ker_p i (sub hi),f.ker_q i (sub hi),sub_zero]
  · rw [add_dotProduct,dotProduct_add,dotProduct_add,f.pp,f.qq,f.pq,uv];decide
  · rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,f.pp,f.qq,f.pq,uv];decide
  · rw [dotProduct_add,pu,pv,add_zero]
  · rw [dotProduct_sub,pu,pv,sub_zero]
  rw [add_dotProduct,dotProduct_sub,dotProduct_sub,f.pp,f.qq,f.pq,uv];decide

#print axioms Full.complete

end Panel25
