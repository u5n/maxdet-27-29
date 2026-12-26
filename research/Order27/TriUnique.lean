import Order27.TriJoint
import Order27.TriSparse

/-! # Rigidity of the only surviving triple -/
namespace Order27.Tri
open Matrix
open Extensions (Orbit Ordinary digits)
open Forced (Core)
variable {L : List ℕ} {X : Panels L} {F : Three}

def strips : Panels shape :=
  Matrix.of fun i j =>
    if i.val = 21 - 3*j.val ∨ i.val = 22 - 3*j.val then 3 else -1

def last : Three := Matrix.of fun i j => if i = j then 27 else -1

/-- Three disjoint four-cliques, each missing one edge, and three
complete five-cliques. In every damaged cell the new vertex is a
missing edge endpoint. -/
def defect3 := corners shape strips last

def profile3 (j : Fin 3) := ![west,middle,east] j

theorem strips_ord (i) : Ordinary (strips.col i) := by
  intro j
  change strips j i = -1 ∨ strips j i = 3
  simp only [strips,of_apply]
  split
  · exact .inr rfl
  · exact .inl rfl

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

theorem strips_digits (i) : digits shape (strips.col i) = profile3 i := by
  fin_cases i <;> decide +kernel

theorem strips_sparse : Sparse shape profile3 := by
  refine ⟨⟨0,?_⟩,⟨0,?_⟩,⟨0,?_⟩,⟨2,?_⟩,⟨1,?_⟩,⟨0,?_⟩,trivial⟩ <;> decide +kernel

theorem first_order (fit : Fits L X F) (diag : ∀ i, F i i = 27)
    (pd : (corners L X F).PosDef) : F = last := by
  obtain ⟨_,_,_,_,x,y,z⟩ := fit
  have m (i j) : F i j = F j i := mirror pd (.inr i) (.inr j)
  ext i j
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact x
  · exact y
  · exact (m _ _).trans x
  · exact diag 1
  · exact z
  · exact (m _ _).trans y
  · exact (m _ _).trans z
  · exact diag 2

theorem unique (fit : Fits L X F) (o : ∀ i, Ordinary (X.col i))
    (diag : ∀ i, F i i = 27) (pd : (corners L X F).PosDef) :
    Orbit (corners L X F) defect3 := by
  have hF := first_order fit diag pd
  subst F
  obtain ⟨rfl,h0,h1,h2,_⟩ := fit
  have eq (i) : digits shape (X.col i) = digits shape (strips.col i) := by
    rw [strips_digits]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have sp : Sparse shape (fun i => digits shape (strips.col i)) := by
    simp only [strips_digits]
    exact strips_sparse
  obtain ⟨e,he,cols⟩ := sparse_equiv o strips_ord eq sp
  refine ⟨Equiv.sumCongr e (Equiv.refl (Fin 3)),?_⟩
  ext (i|i) (j|j)
  · change model 6 shape (e i) (e j) = model 6 shape i j
    simp only [model,Matrix.sub_apply,ones_entry]
    exact congrArg (fun M => M i j - 1) he
  · exact congrFun (cols j) i
  · exact congrFun (cols i) j
  · rfl

end Order27.Tri
