import Order27.TriUnique
import Order27.DuoDepth

/-! # Three disjoint induced paths require at least three deletions -/
namespace Order27.Tri

def Contains {ι : Type} (l m i j k : ι) :=
  l = i ∨ l = j ∨ l = k ∨ m = i ∨ m = j ∨ m = k

theorem obstruction {ι : Type} {G : Mat ι} {i j k : ι}
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (edge : G i j = 3) (bad : G k i ≠ G k j)
    {l m : ι} (c : Clustered (core G l m)) : Contains l m i j k := by
  unfold Contains
  by_contra h
  push Not at h
  obtain ⟨li,lj,lk,mi,mj,mk⟩ := h
  exact bad (c.twins ⟨i,Ne.symm li,Ne.symm mi⟩ ⟨j,Ne.symm lj,Ne.symm mj⟩
    (fun e => ij (congrArg Subtype.val e)) edge ⟨k,Ne.symm lk,Ne.symm mk⟩
    (fun e => ki (congrArg Subtype.val e)) (fun e => kj (congrArg Subtype.val e)))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem defect3_deep : ¬ Duo.TwoDeletion defect3 := by
  rintro ⟨i,j,_,h⟩
  have a := obstruction (i:=Sum.inl (⟨21,by decide⟩:Fin shape.sum)) (j:=Sum.inr 0)
    (k:=Sum.inl ⟨23,by decide⟩) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) h
  have b := obstruction (i:=Sum.inl (⟨18,by decide⟩:Fin shape.sum)) (j:=Sum.inr 1)
    (k:=Sum.inl ⟨20,by decide⟩) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) h
  have c := obstruction (i:=Sum.inl (⟨15,by decide⟩:Fin shape.sum)) (j:=Sum.inr 2)
    (k:=Sum.inl ⟨17,by decide⟩) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) h
  let f : Fin shape.sum ⊕ Fin 3 → ℕ := Sum.elim (fun v => (23-v.val)/3) Fin.val
  have A : f i = 0 ∨ f j = 0 := by
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact .inl rfl | exact .inr rfl
  have B : f i = 1 ∨ f j = 1 := by
    rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact .inl rfl | exact .inr rfl
  have C : f i = 2 ∨ f j = 2 := by
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact .inl rfl | exact .inr rfl
  omega

end Order27.Tri
