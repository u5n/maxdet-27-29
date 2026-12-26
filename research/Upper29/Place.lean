import Upper29.Pass

/-!
# Reindexing a principal minor

Use a placement instead of committing to a particular enumeration of the
indices in the original Gram matrix. Greediness transports by swapping
the deleted point with the last point in a bordered matrix.
-/
namespace Upper29
open Matrix Exact

abbrev I := Fin 29
abbrev Set29 := SetN 29

variable {α β : Type} {r d : ℕ} {G : Sq 29} {s : Set29}
    {A : Matrix α α ℤ} {f : α → I} {j : I}

structure Place (G : Sq 29) (s : Set29) (A : Matrix α α ℤ) (f : α → I) : Prop where
  inj : Function.Injective f
  range : ∀ k, k ∈ s ↔ ∃ i, f i = k
  cell : ∀ i k, G (f i) (f k) = A i k

namespace Place

theorem mem (h : Place G s A f) (i : α) : f i ∈ s := (h.range _).mpr ⟨i,rfl⟩

noncomputable def index (h : Place G s A f) : α ≃ s :=
  Equiv.ofBijective (fun i => ⟨f i,h.mem i⟩)
    ⟨fun _ _ e => h.inj (congrArg Subtype.val e),
     fun k => by
       obtain ⟨i,hi⟩ := (h.range _).mp k.property
       exact ⟨i,Subtype.ext hi⟩⟩

theorem card [Fintype α] (h : Place G s A f) : s.card = Fintype.card α := by
  simpa using (Fintype.card_congr h.index).symm

theorem det [Fintype α] [DecidableEq α] (h : Place G s A f) :
    vol G s = A.det := by
  let B := G.submatrix (ix (s:=s)) (ix (s:=s))
  have eq : B.submatrix h.index h.index = A := Matrix.ext (fun i k => h.cell i k)
  rw [← eq,Matrix.det_submatrix_equiv_self]
  rfl

theorem sym (h : Place G s A f) (c : Candidate G d) : Aᵀ = A := by
  ext i k
  rw [Matrix.transpose_apply,← h.cell,← h.cell]
  exact congrArg (fun M : Sq 29 => M (f i) (f k)) c.sym

theorem rename {B : Matrix β β ℤ} (h : Place G s A f)
    (e : β ≃ α) (eq : ∀ i k, A (e i) (e k) = B i k) :
    Place G s B (f ∘ e) := by
  refine ⟨h.inj.comp e.injective,?_,fun i k => (h.cell _ _).trans (eq i k)⟩
  intro k
  rw [h.range]
  exact ⟨fun ⟨i,hi⟩ => ⟨e.symm i,by simpa using hi⟩,fun ⟨i,hi⟩ => ⟨e i,hi⟩⟩

end Place

def spread (f : Fin r → I) (j : I) : Pad r → I := Sum.elim f (fun _ => j)
def row (G : Sq 29) (f : Fin r → I) (j : I) : Vec r := fun i => G (f i) j

variable {f : Fin r → I} {A : Sq r}

theorem Place.grow (h : Place G s A f) (c : Candidate G d) (fresh : j ∉ s) :
    Place G (insert j s) (border A (row G f j)) (spread f j) := by
  have no (i : Fin r) : f i ≠ j := fun e => fresh (e ▸ h.mem i)
  constructor
  · rintro (i|⟨⟩) (k|⟨⟩) eq
    · exact congrArg Sum.inl (h.inj eq)
    · exact (no i eq).elim
    · exact (no k eq.symm).elim
    rfl
  · intro k
    rw [Finset.mem_insert,h.range]
    constructor
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨last,rfl⟩
      exact ⟨.inl i,rfl⟩
    rintro ⟨i|⟨⟩,rfl⟩
    · exact .inr ⟨_,rfl⟩
    exact .inl rfl
  · rintro (i|⟨⟩) (k|⟨⟩)
    · exact h.cell i k
    · rfl
    · exact congrArg (fun M : Sq 29 => M (f k) j) c.sym
    exact c.diag j

theorem Place.deleted (h : Place G s A f) (c : Candidate G d) (fresh : j ∉ s)
    (i : Fin r) :
    vol G (insert j (s.erase (f i))) =
      (border A (row G f j)).adjugate (.inl i) (.inl i) := by
  let B := border A (row G f j)
  let e : Equiv.Perm (Pad r) := Equiv.swap (.inl i) last
  let w := spread f j ∘ e ∘ (Sum.inl : Fin r → Pad r)
  have placed := h.grow c fresh
  have at_i : w i = j := by simp [w,e,spread,last]
  have old (k) (hk : k ≠ i) : w k = f k := by
    have a : (Sum.inl k : Pad r) ≠ .inl i := fun a => hk (Sum.inl.inj a)
    simp only [w,Function.comp_apply,e,
      Equiv.swap_apply_of_ne_of_ne a (by simp [last] : (Sum.inl k : Pad r) ≠ last)]
    rfl
  have inside : Place G (insert j (s.erase (f i)))
      ((B.submatrix e e).submatrix Sum.inl Sum.inl) w := by
    refine ⟨placed.inj.comp (e.injective.comp Sum.inl_injective),?_,
      fun _ _ => placed.cell _ _⟩
    intro k
    rw [Finset.mem_insert,Finset.mem_erase,h.range]
    constructor
    · rintro (rfl|⟨ne,t,rfl⟩)
      · exact ⟨i,at_i⟩
      exact ⟨t,old t (fun eq => ne (congrArg f eq))⟩
    rintro ⟨t,rfl⟩
    by_cases a : t=i
    · exact .inl (a ▸ at_i)
    rw [old t a]
    exact .inr ⟨fun eq => a (h.inj eq),t,rfl⟩
  rw [inside.det,← last_cofactor,Matrix.adjugate_submatrix_equiv_self,Matrix.submatrix_apply]
  simp only [e,Equiv.swap_apply_right]
  rfl

theorem Place.top (h : Place G s A f) (c : Candidate G d) (gr : Greedy G s j) :
    Top A (row G f j) := by
  intro i
  rw [← h.deleted c gr.1 i,← h.det]
  exact gr.2 (f i) (h.mem i)

namespace Edge

def slot : Pad r → ℕ
  | .inl i => i.val
  | .inr _ => r

def relabel (e : Edge) (r : ℕ) (k : Pad r) : Fin (r+1) :=
  ⟨e.toRow r (slot k), Nat.mod_lt _ (by omega)⟩

theorem meets {e : Edge} {g : Raw} {x : Vec r}
    (ok : e.ok g r = true) (eq : ∀ i : Fin r, 1+4*value e.profile i = x i)
    (i k : Pad r) : e.target.mat (r+1) (e.relabel r i) (e.relabel r k) =
      border (g.mat r) x i k := by
  simp only [Edge.ok,every_iff,beq_iff_eq] at ok
  have bound (u : Pad r) : slot u < r+1 := by cases u <;> simp only [slot] <;> omega
  change e.target.cell (e.toRow r (slot i)) (e.toRow r (slot k)) = _
  rw [ok _ (bound i) _ (bound k)]
  cases i with
  | inl i =>
    cases k with
    | inl k =>
      rw [attached,slot,slot,ite_eq_right i.isLt.ne,ite_eq_right k.isLt.ne]
      rfl
    | inr k => simp [attached,slot,i.isLt.ne,eq,border]
  | inr i =>
    cases k with
    | inl k => simp [attached,slot,k.isLt.ne,eq,border]
    | inr k => simp [attached,slot,border]

theorem transport {e : Edge} {g : Raw} {x : Vec r} {w : Pad r → I}
    (ok : e.ok g r = true) (eq : ∀ i : Fin r, 1+4*value e.profile i = x i)
    (c : Candidate G d) (h : Place G s (border (g.mat r) x) w) :
    ∃ w', Place G s (e.target.mat (r+1)) w' := by
  have align (i k : Pad r) := (h.cell i k).trans (meets ok eq i k).symm
  have inj : Function.Injective (e.relabel r) := by
    intro i k same
    by_contra no
    have lt := (c.strict _ _ (fun p => no (h.inj p)) : - (29:ℤ) < G (w i) (w k) ∧
      G (w i) (w k) < 29).2
    rw [align,same,← align k k,c.diag] at lt
    norm_num at lt
  have bij : Function.Bijective (e.relabel r) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by simp [Pad]⟩
  let a := Equiv.ofBijective _ bij
  refine ⟨_,h.rename a.symm ?_⟩
  intro i k
  rw [← meets ok eq]
  change e.target.mat (r+1) (a (a.symm i)) (a (a.symm k)) = _
  rw [a.apply_symm_apply,a.apply_symm_apply]

end Edge
end Upper29
