import Global27.Contract

/-! # Connected coarsening to a high clustered relaxation

Every true twin class stays in one part. Each resulting part is
connected in the original non-minus-one graph, with one distinguished
index. All distinguished indices are pairwise −1 in the original
matrix, including cases with one exceptional entry.
-/
namespace Global27.Hull
open Order27 Order27.Extensions
open Finset (univ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {f g : ι → ι} {G : Mat ι} {i j a b : ι}

def labels (f : ι → ι) := univ.image f

theorem in_labels (f : ι → ι) (i : ι) : f i ∈ labels f :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem drop_label (fi : f i=a) (fj : f j=b) (ne : a ≠ b) :
    (labels (fuse f a b)).card < (labels f).card := by
  apply Finset.card_lt_card
  constructor
  · intro k h
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
    unfold fuse
    split
    · rw [←fi];exact in_labels f i
    exact in_labels f l
  intro h
  obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (h (show b ∈ labels f by rw [←fj];exact in_labels f j))
  unfold fuse at eq
  split at eq <;> contradiction

def Free (G : Mat ι) (f : ι → ι) := ∀ i j, f i ≠ f j → G (f i) (f j) = -1

structure Summit (G : Mat ι) (f : ι → ι) : Prop extends Contract G f where
  free : Free G f
  high : High (pull G f)

theorem possible (p : High G) (c : Contract G f) (h : High (pull G f))
    (bad : ¬ Free G f) :
    ∃ g, Contract G g ∧ High (pull G g) ∧
      (pull G f).det ≤ (pull G g).det ∧
      (labels g).card < (labels f).card ∧
      ∀ i j, f i=f j → g i=g j := by
  unfold Free at bad
  push Not at bad
  obtain ⟨i,j,ne,e⟩ := bad
  have edge : shade G (f i) (f j) ≠ -1 := by rw [shade,ite_eq_right ne];exact e
  have back : shade G (f j) (f i) ≠ -1 := by rw [symmetric p];exact edge
  rcases merge p h ne edge with r|r|r
  · exact ⟨_,c.next rfl rfl back,by rwa [r],(congrArg Matrix.det r.symm).le,
      drop_label rfl rfl ne,fun _ _ => fuse_same⟩
  · exact ⟨_,c.next rfl rfl back,r.1,(r.lt h rfl).le,
      drop_label rfl rfl ne,fun _ _ => fuse_same⟩
  exact ⟨_,c.next rfl rfl edge,r.1,(r.lt h rfl).le,
    drop_label rfl rfl ne.symm,fun _ _ => fuse_same⟩

theorem ascend (p : High G) (c : Contract G f) (h : High (pull G f)) :
    ∃ g, Summit G g ∧ (pull G f).det ≤ (pull G g).det ∧
      ∀ i j, f i=f j → g i=g j := by
  generalize e : (labels f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases isFree : Free G f
    · exact ⟨f,⟨c,isFree,h⟩,le_rfl,fun _ _ eq => eq⟩
    obtain ⟨g,t,q,d,s,m⟩ := possible p c h isFree
    obtain ⟨r,u,l,v⟩ := ih _ (s.trans_eq e) t q rfl
    exact ⟨r,u,d.trans l,fun i j eq => v i j (m i j eq)⟩

theorem coarsen (p : High G) : ∃ f, Summit G f ∧ G.det ≤ (pull G f).det := by
  obtain ⟨f,c,eq⟩ := starting p
  obtain ⟨g,t,h,_⟩ := ascend p c (eq.symm ▸ p)
  exact ⟨g,t,(congrArg Matrix.det eq.symm).trans_le h⟩

omit [Fintype ι] in
theorem free_rows (r : Free G f) (d : i ≠ j) :
    pull G f i j = if f i=f j then 3 else -1 := by
  rw [off _ _ d,shade]
  split
  · rfl
  rename_i e
  exact r _ _ e

omit [Fintype ι] in
theorem Free.cluster (r : Free G f) : Clustered (pull G f) := by
  refine ⟨fun i j d => ?_,fun i j d e k ki kj => ?_⟩
  · rw [free_rows r d];split <;> simp
  rw [free_rows r d] at e
  have eq : f i=f j := by split at e <;> first | assumption | norm_num at e
  rw [free_rows r ki,free_rows r kj,eq]

theorem strict (p : High G) (bad : ¬Clustered G) :
    ∃ f, Summit G f ∧ G.det < (pull G f).det := by
  obtain ⟨f,c,eq⟩ := starting p
  have h : High (pull G f) := eq.symm ▸ p
  have nf : ¬ Free G f := fun s => bad (eq ▸ s.cluster)
  unfold Free at nf
  push Not at nf
  obtain ⟨i,j,ne,e⟩ := nf
  have edge : shade G (f i) (f j) ≠ -1 := by rw [shade,ite_eq_right ne];exact e
  have back : shade G (f j) (f i) ≠ -1 := by rw [symmetric p];exact edge
  rcases merge p h ne edge with same|rise|rise
  · have a : shade G i = shade G j := by
      have ki : fuse f (f i) (f j) i = fuse f (f i) (f j) j :=
        (fuse_at rfl rfl).symm
      funext k
      have h' := same.trans eq
      calc
        shade G i k = shade (pull G (fuse f (f i) (f j))) i k := by rw [h']
        _ = shade (pull G (fuse f (f i) (f j))) j k := by rw [shade_pull,shade_pull,ki]
        _ = shade G j k := by rw [h']
    exact (ne (c.twins i j a)).elim
  · obtain ⟨g,t,q,_⟩ := ascend p (c.next rfl rfl back) rise.1
    exact ⟨g,t,(congrArg Matrix.det eq.symm).trans_lt ((rise.lt h rfl).trans_le q)⟩
  obtain ⟨g,t,q,_⟩ := ascend p (c.next rfl rfl edge) rise.1
  exact ⟨g,t,(congrArg Matrix.det eq.symm).trans_lt ((rise.lt h rfl).trans_le q)⟩

end Global27.Hull
