import Archive27.Incidence
import Archive27.Matching

/-!
# The trailing corner is a union of stars and isolated edges

Use negative entries as edges of a bipartite graph on 6+6 vertices.
An edge has one of three colours. It meets a multiple column, meets a
multiple row, or is isolated. No edge can meet both kinds of centre.
-/

namespace Archive27.Contrast.Corner

open Matrix Finset
open Exact (Sq)

abbrev Vertex := {i : Fin 27 // 21 ≤ i.val}
abbrev Edge (Y : Sq 27) := {p : Vertex × Vertex // Y p.1 p.2 = -1}

variable {Y Z : Sq 27} {o : Bool}

def project (b : Bool) (e : Edge Y) : Vertex := if b then e.val.1 else e.val.2
def side (b : Bool) (Y : Sq 27) := if b then Yᵀ else Y
def degree (Y : Sq 27) (b : Bool) (i : Vertex) := colDefects (side b Y) i

theorem size : Fintype.card Vertex = 6 := by decide +kernel

theorem transpose_side (b : Bool) (Y : Sq 27) : (side b Y)ᵀ = side (!b) Y := by
  cases b <;> simp [side]

theorem model (m : Model Y o) (b : Bool) : Model (side b Y) (if b then !o else o) := by
  cases b
  · exact m
  · exact m.transpose

theorem negative (b : Bool) (e : Edge Y) :
    side b Y (project (!b) e) (project b e) = -1 := by
  cases b <;> exact e.property

theorem coordinates (b : Bool) {e f : Edge Y}
    (h : project b e = project b f) (k : project (!b) e = project (!b) f) : e = f := by
  cases b
  · exact Subtype.ext (Prod.ext k h)
  · exact Subtype.ext (Prod.ext h k)

def flip (Y : Sq 27) : Edge Y ≃ Edge Yᵀ where
  toFun := fun e => ⟨e.val.swap,e.property⟩
  invFun := fun e => ⟨e.val.swap,e.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem card (Y : Sq 27) : Fintype.card (Edge Y) = defects Y := by
  let p (x : Fin 27 × Fin 27) :=
    21 ≤ x.2.val ∧ 21 ≤ x.1.val ∧ Y x.2 x.1 = -1
  let f : Edge Y ≃ {x // p x} := {
    toFun := fun e =>
      ⟨(e.val.2,e.val.1),e.val.1.property,e.val.2.property,e.property⟩
    invFun := fun e =>
      ⟨(⟨e.val.2,e.property.1⟩,⟨e.val.1,e.property.2.1⟩),e.property.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let _ : DecidablePred p := fun _ => by unfold p;infer_instance
  rw [Fintype.card_congr f,Fintype.card_subtype]
  rw [Finset.card_filter,Fintype.sum_prod_type]
  rfl

theorem column_card (Y : Sq 27) (j : Vertex) :
    Fintype.card {e : Edge Y // project false e = j} = colDefects Y j := by
  let p (i : Fin 27) := 21 ≤ i.val ∧ 21 ≤ j.val.val ∧ Y i j = -1
  let f : {e : Edge Y // project false e = j} ≃ {i // p i} := {
    toFun := fun e =>
      ⟨e.val.val.1,e.val.val.1.property,j.property,
        (congrArg (fun u : Vertex => Y e.val.val.1 u) e.property.symm).trans e.val.property⟩
    invFun := fun i => ⟨⟨(⟨i.val,i.property.1⟩,j),i.property.2.2⟩,rfl⟩
    left_inv := fun e => Subtype.ext (Subtype.ext (Prod.ext rfl e.property.symm))
    right_inv := fun _ => rfl }
  let _ : DecidablePred p := fun _ => by unfold p;infer_instance
  rw [Fintype.card_congr f,Fintype.card_subtype]
  simp [p,colDefects]

theorem fibre_card (Y : Sq 27) (b : Bool) (j : Vertex) :
    Fintype.card {e : Edge Y // project b e = j} = degree Y b j := by
  cases b
  · exact column_card Y j
  · let f : {e : Edge Y // project true e = j} ≃
        {e : Edge Yᵀ // project false e = j} :=
      Equiv.subtypeEquiv (flip Y) (fun _ => Iff.rfl)
    exact (Fintype.card_congr f).trans (column_card Yᵀ j)

def valency (b : Bool) (e : Edge Y) := degree Y b (project b e)

theorem multiple_unique (m : Model Y o) (b : Bool) {e f : Edge Y}
    (h : 1 < valency b e) (k : 1 < valency b f) : project b e = project b f := by
  by_contra neq
  have d : (project b e).val ≠ (project b f).val := fun a => neq (Subtype.ext a)
  have s := (model m b).degrees _ _ (project b e).property (project b f).property d
  unfold valency degree at h k
  omega

theorem multiple (b : Bool) {e f : Edge Y}
    (neq : e ≠ f) (eq : project b e = project b f) : 1 < valency b e := by
  rw [valency,← fibre_card]
  exact Fintype.one_lt_card_iff.mpr ⟨⟨e,rfl⟩,⟨f,eq.symm⟩,
    fun h => neq (congrArg Subtype.val h)⟩

theorem leaf (m : Model Y o) (b : Bool) (e : Edge Y)
    (h : 1 < valency b e) : valency (!b) e = 1 := by
  rw [valency,← fibre_card] at h
  obtain ⟨⟨f,eq⟩,neq⟩ := Fintype.exists_ne_of_one_lt_card h ⟨e,rfl⟩
  have dif : (project (!b) e).val ≠ (project (!b) f).val := by
    intro d
    exact neq (Subtype.ext (coordinates b eq (Subtype.ext d.symm)))
  have z := negative b f
  rw [eq] at z
  have s := (model m b).transpose.shared_negative _ _ _
    (project (!b) e).property (project (!b) f).property (project b e).property dif
    (negative b e) z
  rw [transpose_side] at s
  exact s.1

def color (e : Edge Y) : Fin 3 :=
  if 1 < valency false e then 1 else if 1 < valency true e then 2 else 0

def tag (b : Bool) : Fin 3 := if b then 2 else 1

theorem color_tag (m : Model Y o) (b : Bool) (e : Edge Y) :
    color e = tag b ↔ 1 < valency b e := by
  by_cases l : 1 < valency false e
  · have r : valency true e = 1 := leaf m false e l
    cases b <;> simp [color,tag,l,r]
  · cases b <;> by_cases r : 1 < valency true e <;> simp [color,tag,l,r]

theorem same_endpoint (m : Model Y o) (b : Bool) (e f : Edge Y) :
    project b e = project b f ↔ e = f ∨ color e = tag b ∧ color f = tag b := by
  rw [color_tag m,color_tag m]
  constructor
  · intro h
    by_cases a : e = f
    · exact .inl a
    · exact .inr ⟨multiple b a h,multiple b (Ne.symm a) h.symm⟩
  · rintro (rfl | ⟨l,r⟩)
    · rfl
    · exact multiple_unique m b l r

#print axioms same_endpoint

end Archive27.Contrast.Corner
