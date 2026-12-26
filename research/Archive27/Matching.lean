import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Sum

/-!
# Extending a relabelling of edges

A bijection of edges preserving equality of the first coordinates in
both directions induces a permutation on the row indices. The same
argument applies independently to the column indices. Isolated vertices
are matched arbitrarily using finiteness of the ambient index type.
-/

namespace Archive27.Matching

/-- Maps into a finite alphabet with the same equality relation differ
    by a permutation of that alphabet. -/
theorem rename {α β : Type} [Fintype β] (p q : α → β)
    (h : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : Equiv.Perm β, ∀ x, e (p x) = q x := by
  classical
  let f : Set.range p → Set.range q := fun y =>
    ⟨q (Classical.choose y.property),Set.mem_range_self _⟩
  have spec (x : α) (m : p x ∈ Set.range p) : f ⟨p x,m⟩ = ⟨q x,Set.mem_range_self _⟩ :=
    Subtype.ext ((h _ x).mp (Classical.choose_spec m))
  have inj : Function.Injective f := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ eq
    rw [spec x (Set.mem_range_self _),spec y (Set.mem_range_self _)] at eq
    exact Subtype.ext ((h x y).mpr (congrArg Subtype.val eq))
  have surj : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨_,spec x (Set.mem_range_self _)⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨e.extendSubtype,fun x => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self x)]
  exact congrArg Subtype.val (spec x _)

/-- Construct an edge bijection preserving the indicated colour on
    the nose, using only equality of each colour multiplicity. -/
theorem colors {α β γ : Type} (p : α → γ) (q : β → γ)
    [∀ c : γ, Fintype {x // p x = c}] [∀ c : γ, Fintype {x // q x = c}]
    (h : ∀ c, Fintype.card {x // p x = c} = Fintype.card {x // q x = c}) :
    ∃ e : α ≃ β, ∀ x, q (e x) = p x := by
  let f (c : γ) : {x // p x = c} ≃ {x // q x = c} := Fintype.equivOfCardEq (h c)
  let e := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv q))
  exact ⟨e,fun x => (f (p x) ⟨x,rfl⟩).property⟩

end Archive27.Matching
