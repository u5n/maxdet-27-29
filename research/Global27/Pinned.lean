import Global27.Anchor

/-!
# A completion bound for an arbitrary prescribed principal submatrix

Choose any subset, without a maximal-minor assumption. Leave it fixed.
Outside it, the remaining rows may be replaced by clones of original
rows. Distinct surviving rows then have pairwise entry −1. Their
profiles on the fixed subset occur verbatim in the original matrix.

This is a determinant majorant. A replacement need not be an integral
Gram of signs. The final matrix still satisfies the arithmetic
relaxation, so its sizes obey all the packing restrictions.
-/
namespace Global27.Hull
open Order27
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
    {G : Mat ι} {u : ι → β} {f : ι → ι}

/-- Collapse edges inside the fibres of any map. -/
def Quiet (G : Mat ι) (u : ι → β) (f : ι → ι) : Prop :=
  ∀ i j, u i=u j → f i ≠ f j → G (f i) (f j) = -1

structure Keep (G : Mat ι) (u : ι → β) (f : ι → ι) : Prop where
  fixed : ∀ i, f (f i)=f i
  same : ∀ i, u (f i)=u i
  high : High (pull G f)

theorem rise_in_fibre (p : High G) (k : Keep G u f) (bad : ¬ Quiet G u f) :
    ∃ g, Keep G u g ∧ (pull G f).det ≤ (pull G g).det ∧
      (labels g).card < (labels f).card ∧ ∀ i j, f i=f j → g i=g j := by
  unfold Quiet at bad
  push Not at bad
  obtain ⟨i,j,eq,ne,x⟩ := bad
  have edge : shade G (f i) (f j) ≠ -1 := by rw [shade,ite_eq_right ne];exact x
  rcases merge p k.high ne edge with r|r|r
  · refine ⟨_,⟨fuse_fixed k.fixed (k.fixed i),same_colour k.same eq,?_⟩,
      (congrArg Matrix.det r.symm).le,drop_label rfl rfl ne,fun _ _ => fuse_same⟩
    rw [r]
    exact k.high
  · exact ⟨_,⟨fuse_fixed k.fixed (k.fixed i),same_colour k.same eq,r.1⟩,
      (r.lt k.high rfl).le,drop_label rfl rfl ne,fun _ _ => fuse_same⟩
  exact ⟨_,⟨fuse_fixed k.fixed (k.fixed j),same_colour k.same eq.symm,r.1⟩,
    (r.lt k.high rfl).le,drop_label rfl rfl ne.symm,fun _ _ => fuse_same⟩

theorem climb_in_fibres (p : High G) (k : Keep G u f) :
    ∃ g, Keep G u g ∧ Quiet G u g ∧ (pull G f).det ≤ (pull G g).det ∧
      ∀ i j, f i=f j → g i=g j := by
  generalize e : (labels f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases q : Quiet G u f
    · exact ⟨f,k,q,le_rfl,fun _ _ h => h⟩
    obtain ⟨g,t,le,lt,w⟩ := rise_in_fibre p k q
    obtain ⟨h,v,m,d,a⟩ := ih _ (lt.trans_eq e) t rfl
    exact ⟨h,v,m,le.trans d,fun i j s => a i j (w i j s)⟩

theorem fibres (p : High G) (u : ι → β) :
    ∃ g, Keep G u g ∧ Quiet G u g ∧ G.det ≤ (pull G g).det := by
  have k : Keep G u id := ⟨fun _ => rfl,fun _ => rfl,(initial p).symm ▸ p⟩
  obtain ⟨g,h,q,d,_⟩ := climb_in_fibres p k
  rw [initial p] at d
  exact ⟨g,h,q,d⟩

variable {S : Finset ι}

structure Pinned (G : Mat ι) (S : Finset ι) (f : ι → ι) : Prop where
  original : High G
  fixed : ∀ i, f (f i)=f i
  pins : ∀ i ∈ S, f i=i
  away : ∀ i ∉ S, f i ∉ S
  free : ∀ i ∉ S, ∀ j ∉ S, f i ≠ f j → G (f i) (f j) = -1
  high : High (pull G f)
  gain : G.det ≤ (pull G f).det

theorem pinned (p : High G) (S : Finset ι) : ∃ f, Pinned G S f := by
  let u := fun i => if i ∈ S then some i else none
  obtain ⟨f,k,q,d⟩ := fibres p u
  refine ⟨f,p,k.fixed,?_,?_,?_,k.high,d⟩
  · intro i hi
    have h := k.same i
    by_cases m : f i ∈ S <;> simp [u,hi,m] at h
    exact h
  · intro i hi m
    have h := k.same i
    simp [u,hi,m] at h
  intro i hi j hj
  exact q i j (by simp [u,hi,hj])

theorem Pinned.principal (k : Pinned G S f) (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
    pull G f i j=G i j := by
  by_cases e : i=j
  · subst j
    rw [diag,k.original.diag];norm_num
  rw [off _ _ e,k.pins _ hi,k.pins _ hj,shade,ite_eq_right e]

theorem Pinned.profile (k : Pinned G S f) (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∉ S) :
    pull G f i j=G i (f j) := by
  have ne : i ≠ j := fun e => hj (e ▸ hi)
  have ex : i ≠ f j := fun e => k.away _ hj (e ▸ hi)
  rw [off _ _ ne,k.pins _ hi,shade,ite_eq_right ex]

theorem Pinned.tail (k : Pinned G S f) (i : ι) (hi : i ∉ S) (j : ι) (hj : j ∉ S)
    (ne : i ≠ j) : pull G f i j = if f i=f j then 3 else -1 := by
  rw [off _ _ ne,shade]
  split
  · rfl
  rename_i d
  exact k.free i hi j hj d

end Global27.Hull
