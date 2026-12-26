import Global27.Place

/-!
# Decreasing order within twin classes is complete

Among placements of the current matrix, minimize the scalar product of
the next column with the vector of row indices. A swap of two interchangeable
vertices preserves the old matrix. Hence the minimum is weakly decreasing
in every such class. No graph canonization hypothesis enters the proof.
-/
namespace Global27
open Matrix Exact

variable {r d : ℕ} {g : Block} {G : Sq 27} {s : Set27} {f : Fin r → I} {j : I}

def weight (G : Sq 27) (j : I) (f : Fin r → I) : ℤ :=
  ∑ i, (i.val:ℤ) * G (f i) j

theorem weight_swap (G : Sq 27) (j : I) (f : Fin r → I)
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

theorem Good.swap (h : Good g r) (a b : Fin r)
    (same : interchangeable g r a b = true) (i k : Fin r) :
    mat g r (Equiv.swap a b i) (Equiv.swap a b k) = mat g r i k := by
  have sym (u v : Fin r) : mat g r u v = mat g r v u :=
    congrArg (fun A : Sq r => A v u) h.sym
  have diag (u : Fin r) : mat g r u u = 27 := h.diag u u.isLt
  have twins (t : Fin r) (na : t ≠ a) (nb : t ≠ b) : mat g r a t = mat g r b t := by
    rw [interchangeable,all_true] at same
    have e := same _ t.isLt
    simp only [Bool.or_eq_true_iff,beq_iff_eq,Fin.val_inj,ne_comm.mp na,ne_comm.mp nb,
      false_or] at e
    exact e
  by_cases ia : i = a
  · subst i
    by_cases ka : k = a
    · subst k; rw [diag,diag]
    by_cases kb : k = b
    · subst k; rw [Equiv.swap_apply_left,Equiv.swap_apply_right,sym]
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ka kb,twins k ka kb]
  by_cases ib : i = b
  · subst i
    by_cases ka : k = a
    · subst k; rw [Equiv.swap_apply_left,Equiv.swap_apply_right,sym]
    by_cases kb : k = b
    · subst k; rw [diag,diag]
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ka kb,twins k ka kb]
  rw [Equiv.swap_apply_of_ne_of_ne ia ib,sym i,sym i k]
  by_cases ka : k = a
  · subst k; rw [Equiv.swap_apply_left,twins i ia ib]
  by_cases kb : k = b
  · subst k; rw [Equiv.swap_apply_right,twins i ia ib]
  rw [Equiv.swap_apply_of_ne_of_ne ka kb]

theorem of_weight (a b : Fin r) (lt : a < b)
    (le : weight G j f ≤ weight G j (f ∘ Equiv.swap a b)) : G (f b) j ≤ G (f a) j := by
  rw [weight_swap G j f a b lt.ne] at le
  by_contra! bad
  have p := mul_pos (sub_pos.mpr (show (a.val:ℤ) < b.val by exact_mod_cast lt))
    (sub_pos.mpr bad)
  linarith

/-- The secondary scan keeps only transpositions fixing the first column.
One pair of placements suffices for both scans. -/
theorem Place.sorted (h : Place G s (mat g r) f) (c : Candidate G d) (i j : I) :
    ∃ w : Fin r → I, Place G s (mat g r) w ∧ Sorted g r zero (column G w i) ∧
      Sorted g r (column G w i) (column G w j) := by
  classical
  let pool := Finset.univ.filter (fun w : Fin r → I => Place G s (mat g r) w)
  obtain ⟨u,mu,first⟩ := Finset.exists_min_image pool (weight G i)
    ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let rest := pool.filter (fun w => weight G i w = weight G i u)
  obtain ⟨w,mw,last⟩ := Finset.exists_min_image rest (weight G j)
    ⟨u,Finset.mem_filter.mpr ⟨mu,rfl⟩⟩
  obtain ⟨mp,e⟩ := Finset.mem_filter.mp mw
  have hw := (Finset.mem_filter.mp mp).2
  have move (a b : Fin r) (eq : interchangeable g r a b = true) :
      w ∘ Equiv.swap a b ∈ pool := by
    have test := hw.rename (Equiv.swap a b) ((h.good c).swap a b eq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,test⟩
  refine ⟨w,hw,?_,?_⟩
  · intro a b lt hr _ eq
    let p : Fin r := ⟨a,lt.trans hr⟩
    let q : Fin r := ⟨b,hr⟩
    rw [show column _ _ _ b = _ from column_apply G w i q,
      show column _ _ _ a = _ from column_apply G w i p]
    exact of_weight p q lt (e.trans_le (first _ (move p q eq)))
  · intro a b lt hr fixed eq
    let p : Fin r := ⟨a,lt.trans hr⟩
    let q : Fin r := ⟨b,hr⟩
    rw [show column _ _ _ b = _ from column_apply G w j q,
      show column _ _ _ a = _ from column_apply G w j p]
    apply of_weight p q lt
    apply last
    refine Finset.mem_filter.mpr ⟨move p q eq,?_⟩
    have hold := (column_apply G w i p).symm.trans (fixed.trans (column_apply G w i q))
    rw [weight_swap G i w p q (show p ≠ q from (show p < q from lt).ne),hold,e]
    ring

theorem Sorted.replace {x y z : Vec} (h : Sorted g r x y) (same : ∀ k < r, z k = x k) :
    Sorted g r z y := by
  intro a b lt hr fixed eq
  rw [same _ hr,same _ (lt.trans hr)] at fixed
  exact h a b lt hr fixed eq

end Global27
