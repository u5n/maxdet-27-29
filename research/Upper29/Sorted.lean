import Upper29.Place

/-!
# Decreasing order within twin classes is complete

Among placements of the current matrix, minimize the scalar product of
the next column with the vector of row indices. A swap of two shifted
twins preserves the old matrix. Hence the minimum is weakly decreasing
in every such class. No graph canonization hypothesis enters the proof.
-/
namespace Upper29
open Matrix Exact

variable {r d : ℕ} {g : Raw} {G : Sq 29} {s : Set29} {f : Fin r → I} {j : I}

def weight (G : Sq 29) (j : I) (f : Fin r → I) : ℤ :=
  ∑ i, (i.val:ℤ) * G (f i) j

theorem weight_swap (G : Sq 29) (j : I) (f : Fin r → I)
    (a b : Fin r) (ne : a ≠ b) :
    weight G j (f ∘ Equiv.swap a b) = weight G j f +
      (a.val:ℤ)*(G (f b) j-G (f a) j) + (b.val:ℤ)*(G (f a) j-G (f b) j) := by
  have line (i : Fin r) :
      (i.val:ℤ) * G ((f ∘ Equiv.swap a b) i) j = (i.val:ℤ)*G (f i) j +
      (if i=a then (a.val:ℤ)*(G (f b) j-G (f a) j) else 0) +
      (if i=b then (b.val:ℤ)*(G (f a) j-G (f b) j) else 0) := by
    by_cases h : i=a
    · subst i; simp [ne]; ring
    by_cases h' : i=b
    · subst i; simp [ne.symm]; ring
    simp [h,h',Equiv.swap_apply_of_ne_of_ne h h']
  simp only [weight,line,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]

theorem Raw.swap (g : Raw) (sy : (g.mat r)ᵀ = g.mat r) (a b : Fin r)
    (same : g.col a = g.col b) (i k : Fin r) :
    g.mat r (Equiv.swap a b i) (Equiv.swap a b k) = g.mat r i k := by
  let v (i k : Fin r) : ℤ := 1+4*value (g.col k) i
  have rep (i k : Fin r) : g.mat r i k = v i k + (if i=k then 28 else 0) := by
    simp only [mat,Matrix.of_apply,cell,Fin.val_inj,v]
  have sym (i k : Fin r) : v i k = v k i := by
    have h : g.mat r i k = g.mat r k i := congrArg (fun A : Sq r => A k i) sy
    rw [rep,rep] at h
    by_cases h' : i=k
    · rw [h']
    simpa [h',Ne.symm h'] using h
  have cols (k : Fin r) : g.col (Equiv.swap a b k) = g.col k := by
    by_cases h : k=a
    · subst k;simpa using same.symm
    by_cases h' : k=b
    · subst k;simpa using same
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have fixed (i k : Fin r) : v i (Equiv.swap a b k) = v i k := by
    unfold v;rw [cols]
  rw [rep,rep,fixed,sym,fixed,sym k i]
  simp

theorem Place.sorted (h : Place G s (g.mat r) f) (c : Candidate G d) (j : I) :
    ∃ w : Fin r → I, Place G s (g.mat r) w ∧
    ∀ a b : Fin r, a < b → g.col a = g.col b → G (w b) j ≤ G (w a) j := by
  classical
  let pool := Finset.univ.filter (fun w : Fin r → I => Place G s (g.mat r) w)
  obtain ⟨w,m,least⟩ := Finset.exists_min_image pool (weight G j)
    ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hw := (Finset.mem_filter.mp m).2
  refine ⟨w,hw,?_⟩
  intro a b lt same
  have test := hw.rename (Equiv.swap a b) (g.swap (h.sym c) a b same)
  have le := least _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,test⟩)
  rw [weight_swap G j w a b lt.ne] at le
  by_contra! bad
  have p := mul_pos (sub_pos.mpr (show (a.val:ℤ) < b.val by exact_mod_cast lt))
    (sub_pos.mpr bad)
  linarith

def letter (z : ℤ) : ℤ := (z-1)/4

theorem encode (c : Candidate G d) (i j : I) (ne : i ≠ j) :
    -7 ≤ letter (G i j) ∧ letter (G i j) ≤ 6 ∧ 1+4*letter (G i j) = G i j := by
  obtain ⟨t,ht⟩ := c.residue i j
  have small := c.strict i j ne
  unfold letter
  omega

theorem Place.capped (h : Place G s (g.mat r) f) (c : Candidate G d)
    (fresh : j ∉ s) :
    ∃ w : Fin r → I, Place G s (g.mat r) w ∧
      ∃ b : Input, Page.Cap g b r ∧ row G w j = values b r := by
  obtain ⟨w,hw,order⟩ := h.sorted c j
  let b : Input := fun i => if hi : i < r then letter (G (w ⟨i,hi⟩) j) else 0
  have at_i (i : Fin r) : b i = letter (G (w i) j) := by simp [b,i.isLt]
  have bound (i : Fin r) := encode c (w i) j (fun e => fresh (e ▸ hw.mem i))
  refine ⟨w,hw,b,?_,?_⟩
  · intro i hi
    let k : Fin r := ⟨i,hi⟩
    rw [show b i = _ from at_i k]
    refine ⟨(bound k).1,(bound k).2.1,?_⟩
    intro pos same
    let u : Fin r := ⟨i-1,by omega⟩
    have ord := order u k (by show i-1 < i;omega) same
    change _ ≤ b u
    rw [at_i]
    unfold letter
    omega
  ext i
  rw [values,at_i]
  exact (bound i).2.2.symm

end Upper29
