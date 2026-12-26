import Order27.Repair

/-! # Reduction to an exact number of principal deletions

For an arbitrary target deletion distance, the largest high determinant
at that distance or beyond it must occur at exactly the target distance.
This applies to the positive definite relaxation. A one-vertex move can
destroy the existence of a sign factorization.
-/

namespace Order27.Frontier
open Matrix Extensions
variable {ι : Type} {G H : Mat ι} {k : ℕ}

/-- Deleting at most k indices leaves disjoint cliques in the 3-graph
and no exceptional entry. -/
def Within (G : Mat ι) (k : ℕ) : Prop :=
  ∃ S : Finset ι, S.card ≤ k ∧
    Clustered (G.submatrix (fun x : {i // i ∉ S} => x.val) Subtype.val)

/-- The least deletion size is k+1. -/
def NextLayer (G : Mat ι) (k : ℕ) : Prop :=
  ¬ Within G k ∧ Within G (k+1)

theorem mono (w : Within G k) {l : ℕ} (le : k ≤ l) : Within G l := by
  obtain ⟨S,h,c⟩ := w
  exact ⟨S,h.trans le,c⟩

theorem of_cluster (c : Clustered G) : Within G k :=
  ⟨∅,by simp,c.restrict Subtype.val_injective⟩

theorem across (same : ∃ i, front G i = front H i) (w : Within H k) :
    Within G (k+1) := by
  classical
  obtain ⟨i,f⟩ := same
  obtain ⟨S,h,c⟩ := w
  refine ⟨insert i S,(Finset.card_insert_le i S).trans (Nat.succ_le_succ h),?_⟩
  let T := {j // j ∉ insert i S}
  let u : T → Drop i := fun j =>
    ⟨j.val, fun e => j.property (Finset.mem_insert.mpr (.inl e))⟩
  let v : T → {j // j ∉ S} := fun j =>
    ⟨j.val, fun e => j.property (Finset.mem_insert.mpr (.inr e))⟩
  have e : Function.Injective v := fun _ _ a => Subtype.ext (congrArg (fun j : {j // j ∉ S} => j.val) a)
  change Clustered ((front G i).submatrix u u)
  rw [f]
  exact c.restrict e

variable [Fintype ι] [DecidableEq ι]

/-- The determinant maximum outside all deletions of size at most k can
be sought on the exact next layer, even if the original input is farther away. -/
theorem maximize (h : High G) (n : ¬ Within G k) :
    ∃ H : Mat ι, High H ∧ NextLayer H k ∧ G.det ≤ H.det ∧
      ∀ B : Mat ι, Relax 27 B → H.det < B.det → Within B k := by
  let S := {B : Mat ι | Relax 27 B ∧ ¬ Within B k}
  have f : S.Finite := (relax_finite 27 ι).subset (fun _ p => p.1)
  have start : G ∈ f.toFinset := f.mem_toFinset.mpr ⟨h.toRelax,n⟩
  obtain ⟨H,mem,best⟩ := f.toFinset.exists_max_image Matrix.det ⟨G,start⟩
  obtain ⟨r,out⟩ := f.mem_toFinset.mp mem
  have le := best G start
  have p : High H := ⟨r,h.size,level_low_iff.mpr (h.raw.trans le)⟩
  have inside (B : Mat ι) (b : Relax 27 B) (lt : H.det < B.det) : Within B k := by
    by_contra bad
    exact lt.not_ge (best B (f.mem_toFinset.mpr ⟨b,bad⟩))
  obtain ⟨B,b,g,same⟩ := one_step p (fun c => out (of_cluster c))
  exact ⟨H,p,⟨out,across same (inside _ b.toRelax (det_increases p g))⟩,le,inside⟩

/-- An exact next-layer bound covers the whole tail. -/
theorem cap_iff (k : ℕ) (u : ℚ) :
    (∀ G : Mat ι, High G → ¬ Within G k → G.det ≤ u) ↔
      ∀ G : Mat ι, High G → NextLayer G k → G.det ≤ u := by
  constructor
  · exact fun b G p h => b G p h.1
  intro b G p h
  obtain ⟨H,q,a,le,_⟩ := maximize p h
  exact le.trans (b H q a)

/-- Farther layers obey a strictly smaller bound. -/
theorem strict (h : High G) (n : ¬ Within G (k+1)) {u : ℚ}
    (bound : ∀ B : Mat ι, High B → NextLayer B k → B.det ≤ u) : G.det < u := by
  obtain ⟨H,p,g,same⟩ := one_step h (fun c => n (of_cluster c))
  exact (det_increases h g).trans_le ((cap_iff k u).mpr bound H p
    (fun w => n (across same w)))

/-- To certify a maximum deletion distance for high relaxations, it is
enough to exclude the first missing layer. -/
theorem all_within_iff (k : ℕ) :
    (∀ G : Mat ι, High G → Within G k) ↔
      ¬ ∃ G : Mat ι, High G ∧ NextLayer G k := by
  constructor
  · rintro h ⟨G,p,n⟩
    exact n.1 (h G p)
  intro none G p
  by_contra n
  obtain ⟨H,q,a,_⟩ := maximize p n
  exact none ⟨H,q,a⟩

end Order27.Frontier

#check Order27.Frontier.maximize
#print axioms Order27.Frontier.maximize
#check Order27.Frontier.cap_iff
#print axioms Order27.Frontier.cap_iff
#check Order27.Frontier.strict
#print axioms Order27.Frontier.strict
#check Order27.Frontier.all_within_iff
#print axioms Order27.Frontier.all_within_iff
