import Order27.SortProfiles
import Order27.FourFormula
import Order27.Bindings
import Order27.Sharp
import Archive27.ClusterBridge

/-! # From one clustered deletion to both complete Gram structures

The two finite premises of these transfer lemmas are discharged by
separate kernel computations. All matrix arguments are independent of
the number of leaves and of the representation used by the archive.
-/
namespace Order27.Four
open Matrix Exact.Blocks
open Extensions (Orbit face_orbit)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}
variable {X : Exact.Sq 27} {k : ℕ}

def OneDeletion (G : Mat ι) := ∃ i, Clustered (front G i)

theorem sorted_presentation (p : High G) (one : OneDeletion G) :
    ∃ L, fits 26 L = true ∧ L.sum = 26 ∧
      ∃ x, Letters x ∧ Sorted 0 0 L (digits L x) ∧ Orbit G (face (model 6 L) x 27) := by
  obtain ⟨i,del⟩ := one
  have n := drop_card i
  rw [p.size] at n
  have s : Fintype.card (Drop i) = 26 := by omega
  obtain ⟨L,valid,total,⟨e,perm⟩,_⟩ := clustered_model (h:=6) (by decide)
    (p.toRelax.front i) del (by omega)
  rw [s] at valid total
  have a : Orbit G (face (front G i) (tailCol G i) 27) := by
    refine ⟨oneEquiv i, ?_⟩
    rw [one_block p.pd i, p.diag i,Nat.cast_ofNat]
  let x := tailCol G i ∘ e
  have h : Letters x := fun j => p.entries (e j).property
  have o : Orbit G (face (model 6 L) x 27) := a.trans (face_orbit _ _ e perm)
  obtain ⟨y,t,ord⟩ := choose_sorted L x
  exact ⟨L,valid,total,y,t.letters h,ord,o.trans t.orbit⟩

theorem member_of_extension (all : walk 53 26 26 [] = true)
    {L : List ℕ} (valid : fits 26 L = true) (total : L.sum = 26)
    {x : Fin L.sum → ℚ} (h : Letters x) (ord : Sorted 0 0 L (digits L x))
    (pd : (face (model 6 L) x 27).PosDef) (gram : RationalGram (face (model 6 L) x 27))
    (big : 198087192576 ≤ k)
    (sq : (face (model 6 L) x 27).det = (4:ℚ)^26 * (k:ℚ)^2) :
    (L,digits L x) ∈ catalogue := by
  have bound : L.sum ≤ 4*6+3 := by omega
  have obs := Three.deletion_obstruction (h:=6) (by decide) valid bound x pd gram
  exact coverage all valid total (digits_valid h) ord obs big (cost_square valid total h big sq)

theorem single_target (all : walk 53 26 26 [] = true)
    (cert : ∀ z ∈ catalogue, Certified z)
    (s : Exact.Signs X) (c : Exact.Candidate (Exact.gram X) (2^26*k))
    (big : 198087192576 ≤ k) (one : OneDeletion (liftQ (Exact.gram X))) :
    Orbit (liftQ (Exact.gram X)) (liftQ Order27.target) := by
  have d := candidate_det c
  have p : High (liftQ (Exact.gram X)) := by
    refine ⟨candidate_relax c,Fintype.card_fin _,level_low_iff.mpr ?_⟩
    rw [d,R]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast big) _)
      (by positivity)
  obtain ⟨L,v,t,x,h,ord,o⟩ := sorted_presentation p one
  have g : RationalGram (face (model 6 L) x 27) := by
    obtain ⟨e,eq⟩ := o
    rw [← eq]
    exact (candidate_factor c).reindex e
  have mem := member_of_extension all v t h ord (o.relax p.toRelax).pd g big (o.det.symm.trans d)
  exact cert _ mem x h rfl s o

theorem target_clustered : Clustered (liftQ Order27.target) := by
  constructor
  · intro i j ij
    simp only [liftQ_apply,Order27.target,of_apply,ite_eq_right ij]
    split <;> norm_num
  · intro i j ij h k ki kj
    have same : (i.val+1)/7 = (j.val+1)/7 := by
      by_contra ne
      norm_num [Order27.target,ij,ne] at h
    simp only [liftQ_apply,Order27.target,of_apply,ite_eq_right ki,ite_eq_right kj,same]

theorem deletion_transfer (all : walk 53 26 26 [] = true)
    (cert : ∀ z ∈ catalogue, Certified z)
    (s : Exact.Signs X) (n : Exact.Normal X) (size : X.det.natAbs = 2^26*k)
    (big : 198087192576 ≤ k)
    (one : OneDeletion (liftQ (Exact.gram X)) ∨ OneDeletion (liftQ (Exact.gram Xᵀ))) :
    k = 198087192576 ∧
      (∃ e : Equiv.Perm (Fin 27), (Exact.gram X).submatrix e e = Order27.target) ∧
      (∃ f : Equiv.Perm (Fin 27), (Exact.gram Xᵀ).submatrix f f = Order27.target) := by
  have nz : X.det ≠ 0 := by intro z;rw [z] at size;omega
  apply Archive27.clustered_either_side s n size big
  rcases one with l|r
  · have a := Exact.candidate s n nz
    rw [size] at a
    exact .inl ((single_target all cert s a big l).symm.clustered target_clustered)
  · have a := Exact.candidate (Exact.trans_sign s) (Exact.trans_normal n) (by rwa [det_transpose])
    rw [det_transpose,size] at a
    exact .inr ((single_target all cert (Exact.trans_sign s) a big r).symm.clustered target_clustered)

end Order27.Four
