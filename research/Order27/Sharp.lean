import Order27.Punctured
import Order27.Repair
import Order27.ClusteredOptimum

/-! # Exact maximum and unique orbit off the clustered locus

All matrices here are rational positive-definite relaxations with
integer entries in the prescribed residue class. No sign factorization
or square determinant is needed in the extremum theorem.
-/
namespace Order27.Extensions
open Matrix Exact.Blocks
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

theorem high_of_cutoff (r : Relax 27 G) (size : Fintype.card ι = 27)
    (big : cutoff ≤ G.det) : High G :=
  ⟨r,size,level_low_iff.mpr
    ((by norm_num [R,cutoff,critical] : (4:ℚ)^26*R^2 ≤ cutoff).trans big)⟩

theorem letters_of_cutoff (p : High G) (big : cutoff ≤ G.det) : OrdinaryMatrix G := by
  have le : cutoff / ((4:ℚ)^24 * V) ≤ level G := div_le_div_of_nonneg_right big scale_pos.le
  exact ordinary_of_level p (lt_of_lt_of_le (by norm_num [cutoff,critical,V,top,step5,advance])
    (step5_mono le))

theorem canonical_deletion (p : High G) (letters : OrdinaryMatrix G) {i : ι}
    (del : Clustered (front G i)) :
    ∃ L, fits 26 L = true ∧ L.sum = 26 ∧ Clustered (model 6 L) ∧
      ∃ x, Ordinary x ∧ Orbit G (face (model 6 L) x 27) := by
  have n := drop_card i
  rw [p.size] at n
  have s : Fintype.card (Drop i) = 26 := by omega
  obtain ⟨L,valid,total,⟨e,perm⟩,_⟩ := clustered_model (h:=6) (by decide)
    (p.toRelax.front i) del (by omega)
  rw [s] at valid total
  have a : Orbit G (face (front G i) (tailCol G i) 27) := by
    refine ⟨oneEquiv i, ?_⟩
    rw [one_block p.pd i, p.diag i,Nat.cast_ofNat]
  refine ⟨L,valid,total,(show Orbit _ _ from ⟨e,perm⟩).clustered del,
    tailCol G i ∘ e, fun j => letters _ _ (e j).property, ?_⟩
  exact a.trans (face_orbit _ _ e perm)

theorem sharp_deletion (p : High G) (nc : ¬ Clustered G) (big : cutoff ≤ G.det)
    {i : ι} (del : Clustered (front G i)) : Orbit G defect := by
  obtain ⟨L,v,n,c,x,h,e⟩ := canonical_deletion p (letters_of_cutoff p big) del
  rcases canonical_extension v n c h (big.trans_eq e.det) with cl|t
  · exact (nc (e.symm.clustered cl)).elim
  · exact e.trans t

/-- The maximum outside the clustered locus, before taking square roots. -/
theorem nonclustered_bound (r : Relax 27 G) (size : Fintype.card ι = 27)
    (nc : ¬ Clustered G) : G.det ≤ cutoff := by
  by_contra! gt
  obtain ⟨H,h,hn,le,best⟩ := best_outside r nc
  have big := gt.trans_le le
  have p := high_of_cutoff h size big.le
  obtain ⟨A,a,inc,i,eq⟩ := one_step p hn
  have del : Clustered (front H i) := by
    rw [eq]
    exact (best A a.toRelax (det_increases p inc)).restrict Subtype.val_injective
  have d := (sharp_deletion p hn big.le del).det.trans defect_det
  exact big.ne d.symm

/-- All equality cases are simultaneous permutations of the displayed
matrix. The converse and sharpness follow from the explicit witness. -/
theorem nonclustered_extremum (r : Relax 27 G) (size : Fintype.card ι = 27) :
    (¬ Clustered G ∧ cutoff ≤ G.det) ↔ Orbit G defect := by
  constructor
  · rintro ⟨nc,big⟩
    have p := high_of_cutoff r size big
    obtain ⟨A,a,inc,i,eq⟩ := one_step p nc
    have cl : Clustered A := by
      by_contra no
      exact (big.trans_lt (det_increases p inc)).not_ge (nonclustered_bound a.toRelax size no)
    apply sharp_deletion p nc big (i:=i)
    rw [eq]
    exact cl.restrict Subtype.val_injective
  · intro e
    exact ⟨fun c => defect_not_clustered (e.clustered c),(e.det.trans defect_det).symm.le⟩

theorem sharp_candidate {A : Exact.Sq 27} {k : ℕ} (c : Exact.Candidate A (2^26*k)) :
    k ≤ 204263954849 := by
  by_cases cl : Clustered (liftQ A)
  · exact (clustered_upper c cl).trans (by decide)
  have cap := nonclustered_bound (candidate_relax c) (Fintype.card_fin _) cl
  rw [candidate_det c,cutoff] at cap
  have size : k^2 ≤ critical := by exact_mod_cast le_of_mul_le_mul_left cap (by positivity)
  by_contra! gt
  exact (by decide : ¬ 204263954850^2 ≤ critical)
    ((Nat.pow_le_pow_left (Nat.succ_le_of_lt gt) _).trans size)

theorem upper_gap : Exact.Upper 27 (2^26*204263954849) :=
  upper_of_candidate sharp_candidate

end Order27.Extensions
