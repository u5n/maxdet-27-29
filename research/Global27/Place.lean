import Global27.Walk

/-!
# Reindexing a principal minor

Use a placement instead of committing to a particular enumeration of the
indices in the original Gram matrix. Greediness transports by swapping
the deleted point with the last point in a bordered matrix.
-/
namespace Global27
open Matrix Exact

abbrev I := Fin 27
abbrev Set27 := SetN 27

variable {α β : Type} {r d : ℕ} {G : Sq 27} {s : Set27}
    {A : Matrix α α ℤ} {f : α → I} {j : I}

structure Place (G : Sq 27) (s : Set27) (A : Matrix α α ℤ) (f : α → I) : Prop where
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
  exact congrArg (fun M : Sq 27 => M (f i) (f k)) c.sym

theorem rename {B : Matrix β β ℤ} (h : Place G s A f)
    (e : β ≃ α) (eq : ∀ i k, A (e i) (e k) = B i k) :
    Place G s B (f ∘ e) := by
  refine ⟨h.inj.comp e.injective,?_,fun i k => (h.cell _ _).trans (eq i k)⟩
  intro k
  rw [h.range]
  exact ⟨fun ⟨i,hi⟩ => ⟨e.symm i,by simpa using hi⟩,fun ⟨i,hi⟩ => ⟨e i,hi⟩⟩

end Place

def spread (f : Fin r → I) (j : I) : Pad r → I := Sum.elim f (fun _ => j)
def row (G : Sq 27) (f : Fin r → I) (j : I) : IVec r := fun i => G (f i) j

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
    · exact congrArg (fun M : Sq 27 => M (f k) j) c.sym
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

variable {g : Block} {x : Vec}

def column (G : Sq 27) (f : Fin r → I) (j : I) : Vec :=
  fun i => if h : i < r then G (f ⟨i,h⟩) j else 0

@[simp] theorem column_apply (G : Sq 27) (f : Fin r → I) (j : I) (i : Fin r) :
    column G f j i = G (f i) j := by simp [column,i.isLt]

theorem proj_col (G : Sq 27) (f : Fin r → I) (j : I) :
    proj (column G f j) r = row G f j := funext (column_apply G f j)

def add (f : Fin r → I) (j : I) : Fin (r+1) → I := spread f j ∘ (slot r).symm

namespace Place

theorem good (h : Place G s (mat g r) f) (c : Candidate G d) : Good g r := by
  have eq : G.submatrix f f = mat g r := Matrix.ext h.cell
  refine ⟨eq ▸ c.pd.submatrix h.inj,h.sym c,fun i hi => ?_⟩
  let k : Fin r := ⟨i,hi⟩
  exact (h.cell k k).symm.trans (c.diag _)

theorem top (h : Place G s (mat g r) f) (c : Candidate G d) (gr : Greedy G s j) :
    Top g r (column G f j) := by
  intro i
  rw [proj_col,← h.deleted c gr.1 i,← h.det]
  exact gr.2 (f i) (h.mem i)

theorem extend (h : Place G s (mat g r) f) (c : Candidate G d) (fresh : j ∉ s)
    (agree : proj x r = row G f j) :
    Place G (insert j s) (mat (new g r x) (r+1)) (add f j) := by
  apply (h.grow c fresh).rename (slot r).symm
  intro i k
  rw [←agree,←mat_new,submatrix_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem value_col (h : Place G s (mat g r) f) (c : Candidate G d) (fresh : j ∉ s) :
    value g r (column G f j) = vol G (insert j s) := by
  rw [(h.grow c fresh).det,eval_border (h.good c).pos.ne',value,proj_col]
  rfl

theorem full {w : I → I} (h : Place G Finset.univ (mat g 27) w) :
    ∃ e : Equiv.Perm I, G.submatrix e e = mat g 27 := by
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h.inj), Matrix.ext h.cell⟩

end Place

theorem Fits.col {busy : Bool} {a : Choice} (h : Fits g r (column G f j) busy a) :
    proj a.x r = row G f j := by
  rw [← proj_col]
  exact funext (fun i => h.same i i.isLt)

end Global27
