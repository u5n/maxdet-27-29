import Global27.Colour

/-! # The exact sorted list of fibre sizes

This strengthens the unlabelled partition argument in
`Order27.Partition` by maintaining the original labels.
-/
namespace Global27.Hull
open Order27 Exact.Blocks Matrix
variable {ι β : Type} [Fintype ι] [DecidableEq β] {G : Mat ι}
    {u : ι → β} {B : List β} {L : List ℕ} {b : β}

def fibre (u : ι → β) (b : β) := Fintype.card {i : ι // u i=b}

structure Shape (u : ι → β) (B : List β) (L : List ℕ) : Prop where
  distinct : B.Nodup
  complete : ∀ i, u i ∈ B
  live : ∀ b ∈ B, ∃ i, u i = b
  sizes : B.map (fibre u) = L

def Cellwise (G : Mat ι) (u : ι → β) := ∀ i j, G i j ≠ -1 ↔ u i=u j

theorem Cellwise.size (h : Cellwise G u) (i : ι) : fibre u (u i) = Fintype.card (Cell G i) := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun j => eq_comm.trans (h i j).symm)

def away (u : ι → β) {G : Mat ι} (i : ι) (x : Outside G i) := u x

omit [Fintype ι] [DecidableEq β] in
theorem Cellwise.rest (h : Cellwise G u) (i : ι) :
    Cellwise (outside G i) (away u i) := fun x y => h x y

theorem Cellwise.skip (h : Cellwise G u) (i : ι) (ne : u i ≠ b) :
    fibre (away (G:=G) u i) b = fibre u b := by
  let back : {x // u x = b} → Outside G i :=
    fun k => ⟨k.val,fun e => ne (((h _ _).mp e).trans k.property)⟩
  apply Fintype.card_congr
  exact ⟨fun k => ⟨k.val.val,k.property⟩,fun k => ⟨back k,k.property⟩,
    fun _ => rfl,fun _ => rfl⟩

theorem Shape.prepend (h : Cellwise G u) (i : ι)
    (s : Shape (away (G:=G) u i) B L) :
    Shape u (u i :: B) (Fintype.card (Cell G i) :: L) := by
  have fresh : ∀ b ∈ B, u i ≠ b := by
    intro k mem
    obtain ⟨x,rfl⟩ := s.live k mem
    exact fun e => x.property ((h i x).mpr e)
  refine ⟨List.nodup_cons.mpr ⟨fun e => fresh _ e rfl,s.distinct⟩,?_,?_,?_⟩
  · intro j
    by_cases e : u i = u j
    · exact List.mem_cons.mpr (.inl e.symm)
    exact List.mem_cons.mpr (.inr (s.complete ⟨j,fun t => e ((h _ _).mp t)⟩))
  · intro k mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := s.live _ m
    exact ⟨x,hx⟩
  rw [List.map_cons,h.size,←s.sizes]
  exact congrArg _ (List.map_congr_left (fun _ m => (h.skip i (fresh _ m)).symm))

variable [DecidableEq ι]

theorem labelled (r : Relax 27 G) (c : Clustered G) (h : Cellwise G u)
    {cap : ℕ} (many : ∀ i, Fintype.card (Cell G i) ≤ cap) :
    ∃ (L : List ℕ) (B : List β), fits cap L = true ∧ L.sum = Fintype.card ι ∧
      Shape u B L ∧ ∃ e : Fin L.sum ≃ ι, (G + ones ι).submatrix e e = packed 6 L := by
  generalize size : Fintype.card ι = m
  induction m using Nat.strong_induction_on generalizing ι cap with
  | _ m ih =>
    rcases isEmpty_or_nonempty ι with emp|ne
    · have e : m = 0 := size.symm.trans (Fintype.card_eq_zero_iff.mpr emp)
      let t : Fin ([] : List ℕ).sum ≃ ι :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin,List.sum_nil,size,e])
      exact ⟨[],[],rfl,e.symm,⟨.nil,fun i => isEmptyElim i,by simp,rfl⟩,
        t,Matrix.ext (fun i => isEmptyElim (t i))⟩
    obtain ⟨i,_,mx⟩ := Finset.univ.exists_max_image
      (fun j => Fintype.card (Cell G j)) Finset.univ_nonempty
    have pos := cell_pos r i
    have card := Fintype.card_congr (split G i)
    rw [Fintype.card_sum,size] at card
    have cap' (k : Outside G i) : Fintype.card (Cell (outside G i) k) ≤
        Fintype.card (Cell G i) :=
      (cell_bound G Subtype.val_injective k).trans (mx k (Finset.mem_univ _))
    obtain ⟨L,B,valid,total,s,e,eq⟩ := ih (Fintype.card (Outside G i)) (by omega)
      (r.restrict Subtype.val_injective) (c.restrict Subtype.val_injective) (h.rest i) cap' rfl
    refine ⟨Fintype.card (Cell G i) :: L,u i :: B,?_,?_,s.prepend h i,?_⟩
    · simp only [fits,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨pos,many i⟩,valid⟩
    · rw [List.sum_cons,total,card]
    change (outside G i + ones (Outside G i)).submatrix e e = _ at eq
    obtain ⟨f,hf⟩ := pack_step (ι:=Cell G i) e eq
    rw [←split_eq (h:=6) r c i] at hf
    refine ⟨f.trans (split G i),?_⟩
    rw [submatrix_submatrix] at hf
    exact hf

omit [Fintype ι] in
theorem cellwise_free {f : ι → ι} (r : Free G f) : Cellwise (pull G f) f := by
  intro i j
  by_cases h : i=j
  · subst j;rw [diag];norm_num
  rw [free_rows r h]
  split <;> simp_all
  norm_num

theorem shape {f : ι → ι} (p : High (pull G f)) (r : Free G f) :
    ∃ (L : List ℕ) (B : List ι), fits 27 L = true ∧ L.sum = 27 ∧ Shape f B L ∧
      (pull G f).det = (4:ℚ)^26 * weight 1 0 L := by
  obtain ⟨L,B,v,t,s,e,eq⟩ := labelled p.toRelax r.cluster (cellwise_free r)
    (fun i => Fintype.card_subtype_le _)
  rw [p.size] at v t
  have u : (pull G f).submatrix e e = model 6 L := by
    rw [model,←eq]
    ext i j
    simp [ones_entry]
  refine ⟨L,B,v,t,s,?_⟩
  have z := (realization (h:=6) (by decide) v (by omega)).2
  rw [←u,det_submatrix_equiv_self,t,value_six] at z
  linarith only [z]

end Global27.Hull
