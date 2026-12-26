import Order27.PermuteBlocks
import Order27.ClusteredOptimum

/-! # Binding a four-letter label to an actual sign-Gram test

Each terminal check supplies a column, a permutation and a reference
matrix. The kernel checks the complete block counts and all 729 entries.
No hash, determinant label or external graph isomorphism is trusted.
-/
namespace Order27.Four
open Matrix
open Extensions (Orbit)

def readPerm (a : List ℕ) (i : Fin 27) : Fin 27 :=
  ⟨a[i.val]?.getD 0 % 27, Nat.mod_lt _ (by decide)⟩

def readColumn (L : List ℕ) (a : List ℤ) : Fin L.sum → ℚ :=
  fun i => (a[i.val]?.getD 0 : ℤ)

def flatten {L : List ℕ} (n : L.sum = 26) : Fin 27 ≃ Fin L.sum ⊕ Unit :=
  ((finCongr (show 27 = L.sum + 1 by omega)).trans finSumFinEquiv.symm).trans
    (Equiv.sumCongr (Equiv.refl _) ⟨fun _ => (),fun _ => 0,
      fun i => Subsingleton.elim _ i,fun i => Subsingleton.elim _ i⟩)

theorem exact_sign_orbit {X A : Exact.Sq 27} (s : Exact.Signs X)
    (o : Orbit (liftQ (Exact.gram X)) (liftQ A)) :
    ∃ Y : Exact.Sq 27, Exact.Signs Y ∧ Exact.gram Y = A := by
  obtain ⟨e,he⟩ := o
  let Y := X.submatrix e id
  refine ⟨Y,fun i j => s (e i) j,?_⟩
  ext i j
  apply Int.cast_injective (α:=ℚ)
  exact congrArg (fun M => M i j) he

def Accept (A : Exact.Sq 27) :=
  A = Order27.target ∨ ∀ {Y : Exact.Sq 27}, Exact.Signs Y → Exact.gram Y ≠ A

def Certified (key : Record) :=
  ∀ x : Fin key.1.sum → ℚ, Letters x → digits key.1 x = key.2 →
  ∀ {X : Exact.Sq 27}, Exact.Signs X →
    Orbit (liftQ (Exact.gram X)) (face (model 6 key.1) x 27) →
    Orbit (liftQ (Exact.gram X)) (liftQ Order27.target)

theorem bind_label (key : Record) (A : Exact.Sq 27) (word : List ℤ) (perm : List ℕ)
    (n : key.1.sum = 26) (accepted : Accept A)
    (letters : Letters (readColumn key.1 word))
    (d : digits key.1 (readColumn key.1 word) = key.2)
    (inj : ∀ t : Fin 27 × Fin 27, readPerm perm t.1 = readPerm perm t.2 → t.1 = t.2)
    (align : ∀ t : Fin 27 × Fin 27,
      face (model 6 key.1) (readColumn key.1 word) 27 (flatten n t.1) (flatten n t.2) =
      liftQ A (readPerm perm t.1) (readPerm perm t.2)) :
    Certified key := by
  intro x h e X s o
  have f : Function.Injective (readPerm perm) := fun i j => inj (i,j)
  let a : Equiv.Perm (Fin 27) :=
    Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp f)
  let M := face (model 6 key.1) (readColumn key.1 word) 27
  have t : Orbit M (liftQ A) := by
    refine ⟨a.symm.trans (flatten n),?_⟩
    ext i j
    have eq := align (a.symm i,a.symm j)
    change M _ _ = liftQ A (a (a.symm i)) (a (a.symm j)) at eq
    rw [a.apply_symm_apply,a.apply_symm_apply] at eq
    exact eq
  have result := (o.trans (same_of_digits h letters (e.trans d.symm)).orbit).trans t
  rcases accepted with eq|bad
  · rw [← eq]
    exact result
  · obtain ⟨Y,hY,eq⟩ := exact_sign_orbit s result
    exact (bad hY eq).elim

end Order27.Four
