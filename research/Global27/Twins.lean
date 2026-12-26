import Global27.Sort

/-! # Independent sorting of the second face

For a placed core the transposition classes form an equivalence relation.
We can sort the second profile in a fresh placement whose indices move
only inside their own classes. Later we restore the class multiplicities
in the placement used for the first profile.
-/
namespace Global27
open Matrix Exact

variable {r d : ℕ} {G : Sq 27} {s : Set27} {f : Fin r → I} {g : Block} {i j k : Fin r}

def Twin (g : Block) (i j : Fin r) : Prop := interchangeable g r i j = true

theorem twin_iff :
    Twin g i j ↔ ∀ k : Fin r, k ≠ i → k ≠ j → mat g r i k = mat g r j k := by
  rw [Twin,interchangeable,all_true]
  constructor
  · intro h k a b
    have e := h k k.isLt
    simp only [Bool.or_eq_true_iff,beq_iff_eq,Fin.val_inj,ne_comm.mp a,ne_comm.mp b,
      false_or] at e
    exact e
  intro h k hk
  let u : Fin r := ⟨k,hk⟩
  simp only [Bool.or_eq_true_iff,beq_iff_eq]
  by_cases a : u=i
  · exact .inl (.inl (congrArg Fin.val a.symm))
  by_cases b : u=j
  · exact .inl (.inr (congrArg Fin.val b.symm))
  exact .inr (h u a b)

theorem Twin.refl (g : Block) (i : Fin r) : Twin g i i :=
  twin_iff.mpr (fun _ _ _ => rfl)

theorem Twin.symm (x : Twin g i j) : Twin g j i :=
  twin_iff.mpr (fun u a b => (twin_iff.mp x u b a).symm)

theorem Twin.trans (x : Twin g i j) (y : Twin g j k) (h : Good g r) : Twin g i k := by
  by_cases eq : i=k
  · subst k;exact Twin.refl _ _
  rw [twin_iff] at x y ⊢
  intro u a b
  by_cases mid : u=j
  · subst u
    have sym (v w : Fin r) : mat g r v w = mat g r w v :=
      congrArg (fun A : Sq r => A w v) h.sym
    rw [sym i, y i a.symm eq,sym k i,x k (Ne.symm eq) b.symm,sym j k]
  exact (x u a mid).trans (y u mid b)

def Within (g : Block) (p : Equiv.Perm (Fin r)) : Prop := ∀ i, Twin g i (p i)

theorem Within.swap {p : Equiv.Perm (Fin r)} (w : Within g p) (h : Good g r)
    (eq : Twin g i j) : Within g ((Equiv.swap i j).trans p) := by
  intro k
  have first : Twin g k (Equiv.swap i j k) := by
    by_cases a : k=i
    · subst k; rw [Equiv.swap_apply_left]; exact eq
    by_cases b : k=j
    · subst k; rw [Equiv.swap_apply_right]; exact eq.symm
    rw [Equiv.swap_apply_of_ne_of_ne a b]
    exact Twin.refl _ _
  exact first.trans (w _) h

theorem Place.independent (h : Place G s (mat g r) f) (c : Candidate G d) (a : I) :
    ∃ p : Equiv.Perm (Fin r), Within g p ∧ Place G s (mat g r) (f ∘ p) ∧
      Sorted g r zero (column G (f ∘ p) a) := by
  classical
  let pool := Finset.univ.filter (fun p : Equiv.Perm (Fin r) =>
    Within g p ∧ Place G s (mat g r) (f ∘ p))
  have nonempty : pool.Nonempty := ⟨Equiv.refl _,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun i => Twin.refl _ i,h⟩⟩
  obtain ⟨p,m,least⟩ := Finset.exists_min_image pool (fun p => weight G a (f ∘ p)) nonempty
  obtain ⟨_,stay,pos⟩ := Finset.mem_filter.mp m
  refine ⟨p,stay,pos,?_⟩
  intro i j lt hr _ eq
  let u : Fin r := ⟨i,lt.trans hr⟩
  let v : Fin r := ⟨j,hr⟩
  have twin : Twin g u v := eq
  have swapped := pos.rename (Equiv.swap u v) ((h.good c).swap u v eq)
  have allowed : (Equiv.swap u v).trans p ∈ pool :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,stay.swap (h.good c) twin,swapped⟩
  rw [show column _ _ _ i = _ from column_apply G (f ∘ p) a u,
    show column _ _ _ j = _ from column_apply G (f ∘ p) a v]
  exact of_weight u v lt (least _ allowed)

end Global27
