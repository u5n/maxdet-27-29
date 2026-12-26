import Types29.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# From at most five distinct shifted rows to five nonempty blocks

Splitting a class is allowed. This lets the finite check work in
one fixed dimension even when fewer than five classes occur.
-/
namespace Types29
open Exact Matrix

def shifted (G : Sq 29) : Sq 29 := G - (28:ℤ) • (1 : Sq 29)

def rowCount (G : Sq 29) : ℕ := (Finset.univ.image fun i => shifted G i).card

private theorem representatives {G : Sq 29} (h : rowCount G ≤ 5) :
    ∃ u : SetN 29, u.card = 5 ∧ ∀ i : I, ∃ j ∈ u, shifted G i = shifted G j := by
  let d := Finset.univ.image (fun i => shifted G i)
  have existsRep (x : d) : ∃ i : I, shifted G i = x.val := by
    obtain ⟨i,_,q⟩ := Finset.mem_image.mp x.property
    exact ⟨i,q⟩
  choose rep eq using existsRep
  let s := Finset.univ.image rep
  have le : s.card ≤ 5 := by
    have e : s.card ≤ (Finset.univ : Finset d).card := Finset.card_image_le
    rw [Finset.card_univ,Fintype.card_coe] at e
    exact e.trans h
  obtain ⟨u,sub,_,size⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ s) le (by simp [I])
  refine ⟨u,size,?_⟩
  intro i
  let x : d := ⟨shifted G i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  exact ⟨rep x,sub (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩),(eq x).symm⟩

theorem label {G : Sq 29} (h : rowCount G ≤ 5) :
    ∃ (f : I → J) (g : J → I), Function.LeftInverse f g ∧
      Antitone (sizes f) ∧ ∀ i, shifted G i = shifted G (g (f i)) := by
  obtain ⟨u,size,cov⟩ := representatives h
  let e : u ≃ J := Finset.equivFinOfCardEq size
  choose r hr er using cov
  let b (i : I) := if hi : i ∈ u then e ⟨i,hi⟩ else e ⟨r i,hr i⟩
  let t (a : J) := (e.symm a).val
  have tb : Function.LeftInverse b t := by
    intro a
    unfold b
    rw [dite_eq_left (show t a ∈ u from (e.symm a).property)]
    exact e.apply_symm_apply a
  have same (i : I) : shifted G i = shifted G (t (b i)) := by
    by_cases hi : i ∈ u
    · simp [b,t,hi]
    simpa [b,t,hi] using er i
  let neg (j : J) := -sizes b j
  let p := Tuple.sort neg
  let f (i : I) := p.symm (b i)
  let g (a : J) := t (p a)
  have cnt (a : J) : sizes f a = sizes b (p a) := by
    have v : members f a = members b (p a) := by
      ext i
      simp [members,f,p.symm_apply_eq]
    rw [sizes,sizes,v]
  refine ⟨f,g,?_,?_,?_⟩
  · intro a
    exact (congrArg p.symm (tb (p a))).trans (p.symm_apply_apply a)
  · intro a b' ab
    have v : -sizes b (p a) ≤ -sizes b (p b') := Tuple.monotone_sort neg ab
    rw [cnt,cnt]
    exact neg_le_neg_iff.mp v
  intro i
  simpa [f,g] using same i

theorem count_total (f : I → J) : ∑ a, sizes f a = 29 := by
  have t := Finset.sum_fiberwise Finset.univ f (fun _ => (1:ℤ))
  simpa [sizes,members,I] using t

theorem count_positive {f : I → J} (sur : Function.Surjective f) (a : J) :
    0 < sizes f a := by
  obtain ⟨i,e⟩ := sur a
  have k : 0 < (members f a).card := Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  unfold sizes
  omega

structure Frame (X : Sq 29) (f : I → J) (C : Sq 5) : Prop extends Model X f (sizes f) C where
  sur : Function.Surjective f
  sorted : Antitone (sizes f)
  symm : Cᵀ = C
  self : ∀ a, C a a = 1
  off : ∀ a b, a ≠ b → -29 < C a b ∧ C a b < 29 ∧ 4 ∣ C a b - 29

theorem frame {X : Sq 29} (s : Signs X) (n : Normal X) (nz : X.det ≠ 0)
    (few : rowCount (gram X) ≤ 5) :
    ∃ f C, Frame X f C := by
  obtain ⟨f,g,fg,ord,rows⟩ := label few
  let S := shifted (gram X)
  let C := S.submatrix g g
  have h := candidate s n nz
  have sy : Sᵀ = S := by simp [S,shifted,h.sym]
  have flip (i j : I) : S j i = S i j := congrArg (fun M : Sq 29 => M i j) sy
  have cell (i j : I) : S i j = C (f i) (f j) := by
    change S i j = S (g (f i)) (g (f j))
    exact (congrFun (rows i) j).trans ((flip j _).trans
      ((congrFun (rows j) _).trans (flip _ _)))
  have eq : S = inc f * C * (inc f)ᵀ := by
    ext i j
    rw [entry,cell]
  refine ⟨f,C,⟨⟨s,nz,rfl,?_⟩,fg.surjective,ord,?_,?_,?_⟩⟩
  · rw [← eq]
    exact (add_sub_cancel _ _).symm
  · rw [show C = S.submatrix g g from rfl,Matrix.transpose_submatrix,sy]
  · intro a
    simp only [C,S,shifted,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,h.diag,Matrix.one_apply_eq]
    decide
  intro a b ne
  have t := h.strict _ _ (fg.injective.ne ne)
  have u := h.residue (g a) (g b)
  simp only [C,S,shifted,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply_ne (fg.injective.ne ne),mul_zero,sub_zero]
  omega

end Types29
