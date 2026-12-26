import Order27.Repair
import Order27.MeanForm

/-! # Maximizing while preserving an arbitrary specified principal block

Every off-diagonal entry touching the complement is required to be −1
or 3. At the restricted maximum the complement splits into cliques.
In fact its three-edges have identical profiles even on the fixed block.
-/
namespace Order27.Forced
open Matrix
open Extensions (Ordinary better_clone clone det_increases)

variable {ι κ : Type} {e : κ ↪ ι} {G H : Mat ι}

abbrev Outside (e : κ ↪ ι) := {i // ∀ k, i ≠ e k}

def separate (e : κ ↪ ι) : Outside e ⊕ κ → ι := Sum.elim Subtype.val e

theorem separate_bij (e : κ ↪ ι) : Function.Bijective (separate e) := by
  constructor
  · rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (i.property j eq).elim
    · exact (j.property i eq.symm).elim
    · exact congrArg Sum.inr (e.injective eq)
  · intro i
    by_cases h : ∃ k, i = e k
    · obtain ⟨k,rfl⟩ := h
      exact ⟨.inr k,rfl⟩
    · exact ⟨.inl ⟨i,fun k eq => h ⟨k,eq⟩⟩,rfl⟩

noncomputable def whole (e : κ ↪ ι) : Outside e ⊕ κ ≃ ι :=
  Equiv.ofBijective (separate e) (separate_bij e)

def Clean (e : κ ↪ ι) (G : Mat ι) :=
  ∀ i : Outside e, ∀ j, i.val ≠ j → G i j = -1 ∨ G i j = 3

structure Agrees (e : κ ↪ ι) (G H : Mat ι) : Prop where
  relax : Relax 27 H
  fixed : ∀ a b, H (e a) (e b) = G (e a) (e b)
  clean : Clean e H

variable [DecidableEq ι]

theorem Agrees.cloned (h : Agrees e G H) (a b : Outside e)
    (r : Relax 27 (clone H a b)) : Agrees e G (clone H a b) := by
  refine ⟨r,?_,?_⟩
  · intro i j
    simp only [clone,of_apply,ite_eq_right (b.property i).symm,ite_eq_right (b.property j).symm]
    exact h.fixed i j
  · intro i j ne
    by_cases ib : i.val = b.val
    · have jb := ib ▸ ne
      by_cases ja : j = a.val
      · right; simp only [clone,of_apply,ite_eq_left ib,ite_eq_right (Ne.symm jb),ite_eq_left ja]
      · simpa only [clone,of_apply,ite_eq_left ib,ite_eq_right (Ne.symm jb),ite_eq_right ja] using
          h.clean a j (Ne.symm ja)
    by_cases jb : j = b.val
    · by_cases ia : i.val = a.val
      · right; simp only [clone,of_apply,ite_eq_right ib,ite_eq_left jb,ite_eq_left ia]
      · simpa only [clone,of_apply,ite_eq_right ib,ite_eq_left jb,ite_eq_right ia] using h.clean i a ia
    simpa only [clone,of_apply,ite_eq_right ib,ite_eq_right jb] using h.clean i j ne

variable [Fintype ι]

theorem fixed_peak (p : High G) (clean : Clean e G) :
    ∃ H : Mat ι, High H ∧ Agrees e G H ∧ G.det ≤ H.det ∧
      Clustered (H.submatrix (Subtype.val : Outside e → ι) Subtype.val) := by
  let S := {A : Mat ι | Agrees e G A}
  have fs : S.Finite := (relax_finite 27 ι).subset (fun _ h => h.relax)
  have hg : G ∈ fs.toFinset := fs.mem_toFinset.mpr ⟨p.toRelax, fun _ _ => rfl, clean⟩
  obtain ⟨H,hH,best⟩ := fs.toFinset.exists_max_image Matrix.det ⟨G,hg⟩
  have a : Agrees e G H := fs.mem_toFinset.mp hH
  have ge := best G hg
  have qh : High H := ⟨a.relax,p.size,level_low_iff.mpr (p.raw.trans ge)⟩
  refine ⟨H,qh,a,ge,fun i j ij => a.clean i j (Subtype.val_injective.ne ij),?_⟩
  intro i j ij edge k ki kj
  by_contra bad
  have ne : profile H i j i ≠ profile H i j j :=
    fun eq => bad (congrFun eq ⟨k,Subtype.val_injective.ne ki,Subtype.val_injective.ne kj⟩)
  obtain ⟨u,v,uv,r,inc⟩ := better_clone qh (Subtype.val_injective.ne ij) edge ne
  apply (det_increases qh inc).not_ge (best _ (fs.mem_toFinset.mpr ?_))
  rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a.cloned i j r
  · exact a.cloned j i r

variable [Fintype κ] [DecidableEq κ]

theorem canonical_corner (p : High G) (clean : Clean e G) :
    ∃ (L : List ℕ) (X : Matrix (Fin L.sum) κ ℚ),
      Core L ∧ L.sum + Fintype.card κ = 27 ∧ (∀ k, Ordinary (X.col k)) ∧
      High (fromBlocks (model 6 L) X Xᵀ (G.submatrix e e)) ∧
      G.det ≤ (fromBlocks (model 6 L) X Xᵀ (G.submatrix e e)).det := by
  obtain ⟨H,h,a,le,c⟩ := fixed_peak p clean
  have sum := (Fintype.card_congr (whole e)).trans p.size
  rw [Fintype.card_sum] at sum
  have m : Fintype.card (Outside e) ≤ 4*6+3 := by omega
  obtain ⟨L,valid,total,⟨f,perm⟩,_⟩ := clustered_model (h:=6) (by decide)
    (h.toRelax.restrict Subtype.val_injective) c m
  let u := (Equiv.sumCongr f (Equiv.refl κ)).trans (whole e)
  let X := H.submatrix (fun i => (f i).val) e
  have eq : H.submatrix u u = fromBlocks (model 6 L) X Xᵀ (G.submatrix e e) := by
    ext (i|i) (j|j)
    · exact congrArg (fun m : Mat (Fin L.sum) => m i j) perm
    · rfl
    · exact mirror h.pd (e i) (f j)
    · exact a.fixed i j
  refine ⟨L,X,⟨by simpa only [total] using valid,total.trans_le m⟩,by rw [total]; exact sum,
    fun k i => a.clean (f i) (e k) ((f i).property k),?_,?_⟩
  · rw [← eq]
    exact h.reindex u
  · rw [← eq,det_submatrix_equiv_self]
    exact le

end Order27.Forced
