import Order27.TriJoint
import Order27.TriCanon
import Order27.DuoBinding

/-! # A certified pair precludes a deep triple -/
namespace Order27.Tri
open Matrix
open Extensions (Ordinary OrdinaryMatrix Orbit)
open Forced (Core)
variable {L : List ℕ} {X : Panels L} {F : Three} {table : List Label}

theorem unblocked (ok : ∀ k ∈ table, Duo.Good k) (size : L.sum = 24)
    (ord : ∀ k, Ordinary (X.col k)) (diag : ∀ i, F i i = 27)
    (pd : (corners L X F).PosDef) (two : ¬ Duo.TwoDeletion (corners L X F)) :
    Clean table X F := by
  intro i j ij o h
  apply Bool.eq_false_iff.mpr
  intro hit
  have mem : (L,Four.digits L (Duo.code (X.col i) (X.col j)),o) ∈ table :=
    of_decide_eq_true hit
  let B := pair (model 6 L) (X.col i) (X.col j) 27 (Duo.edge o)
  have one : Four.OneDeletion B := by
    apply (ok _ mem _ _ (ord i) (ord j) rfl).resolve_right
    rintro ⟨e,_⟩
    have u := Fintype.card_congr e
    simp [size,Duo.shape] at u
  let f : Fin L.sum ⊕ Fin 2 → Fin L.sum ⊕ Fin 3 := Sum.map id ![i,j]
  have inj : Function.Injective f := by
    rintro (u|u) (v|v) e
    · exact congrArg Sum.inl (Sum.inl.inj e)
    · cases e
    · cases e
    · have r : ![i,j] u = ![i,j] v := Sum.inr.inj e
      fin_cases u <;> fin_cases v
      · rfl
      · exact (ij r).elim
      · exact (ij r.symm).elim
      · rfl
  have eq : (corners L X F).submatrix f f = B := by
    ext (u|u) (v|v)
    · rfl
    · fin_cases v <;> rfl
    · fin_cases u <;> rfl
    · fin_cases u <;> fin_cases v
      · exact diag i
      · exact h
      · exact (mirror pd (.inr j) (.inr i)).trans h
      · exact diag j
  obtain ⟨v,c⟩ := one
  have t : Fintype.card (Drop v) = 25 := by
    have r := drop_card v
    simp only [Fintype.card_sum,Fintype.card_fin,size] at r
    omega
  apply two
  apply two_of_principal (by simp [size]) t (inj.comp Subtype.val_injective)
  change Clustered (front ((corners L X F).submatrix f f) v)
  rw [eq]
  exact c

theorem project (ok : ∀ k ∈ table, Duo.Good k)
    (test : audit table L = true) (c : Core L) (size : L.sum = 24)
    (cl : Clustered (model 6 L)) (o : ∀ i, Ordinary (X.col i))
    (diag : ∀ i, F i i = 27) (ord : OrdinaryMatrix F)
    (pd : (corners L X F).PosDef) (two : ¬ Duo.TwoDeletion (corners L X F))
    (big : (4:ℚ)^26*third ≤ (corners L X F).det) :
    ∃ e : Equiv.Perm (Fin 3), Fits L (X.submatrix id e) (F.submatrix e e) := by
  have a := active_all c size cl o diag pd two
  have p := scaled_pd c pd
  have h := shifted_large c size big
  obtain ⟨e,order⟩ := order_exists (raw_test test a (raw_large a diag p h)).2.2
  have r := recorner X F e
  have q : (corners L (X.submatrix id e) (F.submatrix e e)).PosDef := by
    obtain ⟨f,eq⟩ := r
    rw [← eq]
    exact pd.submatrix f.injective
  have n : ¬ Duo.TwoDeletion (corners L (X.submatrix id e) (F.submatrix e e)) :=
    fun t => two (transport r.symm t)
  exact ⟨e,fits_of_test test (fun i => a (e i)) (fun i => diag (e i))
    (fun i j ij => ord _ _ (e.injective.ne ij))
    (unblocked ok size (fun i => o (e i)) (fun i => diag (e i)) q n)
    (scaled_pd c q) (shifted_large c size (big.trans_eq r.det)) order⟩

end Order27.Tri
