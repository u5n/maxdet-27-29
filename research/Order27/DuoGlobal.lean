import Order27.DuoWitness
import Order27.DuoColors
import Order27.DuoTransfer

/-! # Exact extremum beyond the one-deletion locus

A maximizing matrix in this class can be made clustered by deleting
two vertices. Indeed, a strictly improving one-vertex move must land
in the one-deletion locus. The two-column census therefore applies
without a structural hypothesis on the original matrix.
-/
namespace Order27.Duo
open Matrix
open Extensions (Orbit OrdinaryMatrix ordinary_of_level one_step det_increases)
open Four (OneDeletion)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

theorem high_of (r : Relax 27 G) (size : Fintype.card ι = 27)
    (big : cutoff ≤ G.det) : High G :=
  ⟨r,size,level_low_iff.mpr
    ((by norm_num [R,cutoff,second] : (4:ℚ)^26*R^2 ≤ cutoff).trans big)⟩

theorem ordinary_of (p : High G) (big : cutoff ≤ G.det) : OrdinaryMatrix G := by
  have h : cutoff / ((4:ℚ)^24 * V) ≤ level G := div_le_div_of_nonneg_right big scale_pos.le
  exact ordinary_of_level p (lt_of_lt_of_le (by norm_num [cutoff,second,V,top,step5,advance])
    (step5_mono h))

theorem best_deep (r : Relax 27 G) (n : ¬ OneDeletion G) :
    ∃ H : Mat ι, Relax 27 H ∧ ¬ OneDeletion H ∧ G.det ≤ H.det ∧
      ∀ A : Mat ι, Relax 27 A → H.det < A.det → OneDeletion A := by
  let S := {A : Mat ι | Relax 27 A ∧ ¬ OneDeletion A}
  have f : S.Finite := (relax_finite 27 ι).subset (fun _ h => h.1)
  obtain ⟨H,hH,best⟩ := f.toFinset.exists_max_image Matrix.det
    ⟨G,f.mem_toFinset.mpr ⟨r,n⟩⟩
  have h := f.mem_toFinset.mp hH
  refine ⟨H,h.1,h.2,best G (f.mem_toFinset.mpr ⟨r,n⟩),?_⟩
  intro A hA le
  by_contra c
  exact le.not_ge (best A (f.mem_toFinset.mpr ⟨hA,c⟩))

theorem two_at_peak (p : High G) (n : ¬ OneDeletion G)
    (mx : ∀ A : Mat ι, Relax 27 A → G.det < A.det → OneDeletion A) :
    TwoDeletion G := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (p.size.trans_gt (by decide))
  have nc : ¬ Clustered G := fun c => n ⟨i,c.restrict Subtype.val_injective⟩
  obtain ⟨H,h,l,same⟩ := one_step p nc
  exact crossed n (mx H h.toRelax (det_increases p l)) same

theorem peak_orbit (r : Relax 27 G) (size : Fintype.card ι = 27) (n : ¬ OneDeletion G)
    (big : cutoff ≤ G.det) (mx : ∀ A : Mat ι, Relax 27 A → G.det < A.det → OneDeletion A) :
    Orbit G defect2 := by
  have p := high_of r size big
  exact (transfer all_good p (ordinary_of p big) (two_at_peak p n mx) big).resolve_left n

/-- Sharp upper bound whenever every principal one-point deletion
still fails to be a union of cliques. -/
theorem deep_bound (r : Relax 27 G) (size : Fintype.card ι = 27) (n : ¬ OneDeletion G) :
    G.det ≤ cutoff := by
  by_contra! big
  obtain ⟨H,h,n',ge,mx⟩ := best_deep r n
  have o := peak_orbit h size n' (big.le.trans ge) mx
  exact big.not_ge (ge.trans_eq (o.det.trans defect2_det))

/-- Equality is unique up to simultaneous permutations of the vertices. -/
theorem deep_extremum (r : Relax 27 G) (size : Fintype.card ι = 27) :
    ¬ OneDeletion G ∧ cutoff ≤ G.det ↔ Orbit G defect2 := by
  constructor
  · rintro ⟨n,big⟩
    apply peak_orbit r size n big
    intro A h gt
    by_contra ne
    exact gt.not_ge ((deep_bound h size ne).trans big)
  · intro o
    exact ⟨fun h => defect2_deep (transport o h),(o.det.trans defect2_det).symm.le⟩

end Order27.Duo
