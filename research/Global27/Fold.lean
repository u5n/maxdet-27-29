import Global27.Adjoin

/-! # Tracking clones as pullbacks of a single shifted matrix -/
namespace Global27.Hull
open Order27 Order27.Extensions
variable {ι : Type} [DecidableEq ι]

def shade (G : Mat ι) (i j : ι) : ℚ := if i=j then 3 else G i j

def pull (G : Mat ι) (f : ι → ι) : Mat ι :=
  Matrix.of fun i j => if i=j then 27 else shade G (f i) (f j)

def fuse (f : ι → ι) (a b : ι) (k : ι) := if f k=b then a else f k

variable {f : ι → ι} {G : Mat ι} {i j k l a b : ι}

theorem shade_pull (G : Mat ι) (f : ι → ι) (i j : ι) :
    shade (pull G f) i j = shade G (f i) (f j) := by
  by_cases h : i=j
  · subst j;simp [shade]
  simp [shade,h,pull]

theorem off (G : Mat ι) (f : ι → ι) (ij : i ≠ j) :
    pull G f i j = shade G (f i) (f j) := by simp [pull,ij]

theorem diag (G : Mat ι) (f : ι → ι) (i : ι) : pull G f i i = 27 := by simp [pull]

theorem cloned (ij : i ≠ j) :
    clone (pull G f) i j = pull G (Function.update f j (f i)) := by
  ext k l
  by_cases kj : k=j
  · subst k
    by_cases lj : l=j
    · subst l;simp [clone,diag]
    by_cases li : l=i
    · subst l;simp [clone,pull,shade,ij,ij.symm]
    simp [clone,pull,lj,Ne.symm lj,li,Ne.symm li]
  by_cases lj : l=j
  · subst l
    by_cases ki : k=i
    · subst k;simp [clone,pull,shade,ij]
    simp [clone,pull,kj,ki]
  simp [clone,pull,kj,lj]

theorem fuse_same (e : f i = f j) : fuse f a b i = fuse f a b j := by simp [fuse,e]

theorem fuse_at (fi : f i = a) (fj : f j = b) : fuse f a b j = fuse f a b i := by
  simp [fuse,fi,fj]

theorem fuse_update (fj : f j = b) :
    fuse (Function.update f j a) a b = fuse f a b := by
  funext k
  by_cases e : k=j
  · subst k;simp [fuse,fj]
  simp [fuse,e]

theorem restore (fj : f j = b) :
    Function.update (Function.update f j a) j b = f := by
  rw [Function.update_idem,←fj,Function.update_eq_self]

theorem fuse_fixed (fix : ∀ k, f (f k) = f k) (fa : f a = a) :
    ∀ k, fuse f a b (fuse f a b k) = fuse f a b k := by
  intro k
  unfold fuse
  by_cases h : f k=b
  · simp [h,fa]
  simp [h,fix]

variable [Fintype ι]

def count (f : ι → ι) (b : ι) := (Finset.univ.filter fun i => f i=b).card

theorem count_update (fj : f j = b) (ne : a ≠ b) :
    count (Function.update f j a) b + 1 = count f b := by
  let S := Finset.univ.filter fun i => f i=b
  have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fj⟩
  have e : (Finset.univ.filter fun i => Function.update f j a i=b) = S.erase j := by
    ext k
    by_cases h : k=j
    · subst k;simp [ne]
    simp [S,h]
  simp only [count,e]
  exact Finset.card_erase_add_one hj

theorem count_zero (zero : count f b = 0) : fuse f a b = f := by
  have h : ¬ ∃ k, f k = b := by
    rintro ⟨k,h⟩
    exact (Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩ :
      0 < count f b).ne' zero
  funext k
  exact ite_eq_right (fun e => h ⟨k,e⟩)

theorem count_pos (pos : 0 < count f b) : ∃ k, f k = b := by
  obtain ⟨k,h⟩ := Finset.card_pos.mp pos
  exact ⟨k,(Finset.mem_filter.mp h).2⟩

omit [Fintype ι] in
theorem revert (fj : f j = b) (fk : f k = b) (ne : j ≠ k) :
    clone (pull G (Function.update f j a)) k j = pull G f := by
  rw [cloned ne.symm,Function.update_of_ne ne.symm,fk,restore fj]

end Global27.Hull
