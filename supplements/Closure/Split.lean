import Closure.Trees
import Exact.Replay

/-! A concrete finite, executable cover. It is deliberately independent of
the historical C++ enumeration. Its inputs are two integers and the list
of kernel-refuted matrices. -/
namespace Exact.Tree
open Matrix
variable {n k d r u : ℕ} {G : Sq n} {bad : List Item}

def residueOK (A : Sq n) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j => decide (4 ∣ A i j - n)

theorem residue_iff (A : Sq n) :
    residueOK A = true ↔ ∀ i j, 4 ∣ A i j - n := by
  simp [residueOK,List.all_eq_true]

def known (k : ℕ) (G : Sq n) (bad : List Item) : Bool :=
  bad.any fun a => decide (2^(n-1)*k = a.d) &&
    (List.finRange n).all fun i =>
      (List.finRange n).all fun j => decide (G i j = a.matrix n i j)

theorem known_iff :
    known k G bad = true ↔ ∃ a ∈ bad, 2^(n-1)*k = a.d ∧ G = a.matrix n := by
  simp only [known,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,
    List.mem_finRange,forall_const,decide_eq_true_eq]
  exact ⟨fun ⟨a,h,g,f⟩ => ⟨a,h,g,Matrix.ext f⟩,
    fun ⟨a,h,g,f⟩ => ⟨a,h,g,by rw [f];simp⟩⟩

def readK (n : ℕ) (z : ℤ) : ℕ := z.toNat.sqrt / 2^(n-1)

theorem readK_cut (n k : ℕ) : readK n (cut n k) = k := by
  have e : (cut n k).toNat = (2^(n-1)*k)*(2^(n-1)*k) := by
    rw [cut,sq,← Nat.cast_mul,Int.toNat_natCast]
  rw [readK,e,Nat.sqrt_eq,Nat.mul_div_cancel_left _ (by positivity)]

def emit (r u : ℕ) (bad : List Item) (G : Sq n) : Catalogue n :=
  let z := principal G Finset.univ
  let a := readK n z
  if r < a ∧ a ≤ u ∧ z = cut n a ∧ residueOK G = true ∧ known a G bad = false then
    [(a,G)]
  else []

def generate (n r u : ℕ) (bad : List Item) : Catalogue n :=
  (levels n (cut n r) n).flatMap (emit r u bad)

theorem gt_cut (c : Candidate G (2^(n-1)*k)) (above : r < k) : cut n r < G.det := by
  rw [c.square]
  unfold cut
  have lt := Nat.mul_lt_mul_of_pos_left above (show 0 < 2^(n-1) by positivity)
  exact pow_lt_pow_left₀ (by exact_mod_cast lt) (by positivity) (by decide)

/-- This theorem uses a full one-point deletion chain. It works for every
possible choice of the last two points in the two-point formulation. -/
theorem split_all (n r u : ℕ) (bad : List Item) :
    Split n r u bad (generate n r u bad) := by
  intro k above small G c _ _ _ _
  obtain ⟨e,mem⟩ := reaches_end c (gt_cut c above)
  refine ⟨e,?_⟩
  by_cases old : known k (G.submatrix e e) bad = true
  · exact .inr (known_iff.mp old)
  have pos := c.pd.submatrix e.injective
  have det : principal (G.submatrix e e) Finset.univ = cut n k := by
    rw [principal_pd pos,vol_all,Matrix.det_submatrix_equiv_self,c.square]
    rfl
  have hres : residueOK (G.submatrix e e) = true :=
    (residue_iff _).mpr (fun _ _ => c.residue _ _)
  left
  apply List.mem_flatMap.mpr
  refine ⟨_,mem,?_⟩
  simp [emit,det,readK_cut,above,small,hres,old]

def live27 := generate 27 198087192576 308234319090 removed27
def live29 := generate 29 4429211904320 5870798230210 removed29

theorem split27 : Split 27 198087192576 308234319090 removed27 live27 :=
  split_all _ _ _ _
theorem split29 : Split 29 4429211904320 5870798230210 removed29 live29 :=
  split_all _ _ _ _

theorem metadata (h : (k,G) ∈ generate n r u bad) :
    r < k ∧ k ≤ u ∧ G.det = cut n k ∧ (∀ i j, 4 ∣ G i j - n) ∧ known k G bad = false := by
  obtain ⟨A,_,mem⟩ := List.mem_flatMap.mp h
  simp only [emit] at mem
  split at mem
  · rename_i tests
    obtain ⟨gt,le,eq,same,diff⟩ := tests
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    subst A
    rw [← h₁] at gt le eq diff
    have pos : 0 < principal G Finset.univ := by
      rw [eq]
      have : 0 < k := by omega
      unfold cut
      positivity
    have det := principal_safe pos
    rw [vol_all] at det
    exact ⟨gt,le,det.symm.trans eq,(residue_iff _).mp same,diff⟩
  · contradiction

end Exact.Tree
