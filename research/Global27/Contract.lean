import Global27.Merge

/-! # Connected contractions of the shifted rows -/
namespace Global27.Hull
open Order27 Order27.Extensions Relation
variable {ι : Type} [DecidableEq ι]
    {f : ι → ι} {G : Mat ι} {i j a b : ι}

def link (G : Mat ι) (f : ι → ι) (i j : ι) :=
  shade G i j ≠ -1 ∧ f i = f j

structure Contract (G : Mat ι) (f : ι → ι) : Prop where
  fixed : ∀ i, f (f i) = f i
  twins : ∀ i j, shade G i = shade G j → f i = f j
  path : ∀ i, ReflTransGen (link G f) i (f i)

theorem Contract.next (c : Contract G f) (fi : f i=a) (fj : f j=b)
    (adj : shade G b a ≠ -1) : Contract G (fuse f a b) := by
  have fa : f a=a := fi ▸ c.fixed i
  have fb : f b=b := fj ▸ c.fixed j
  refine ⟨fuse_fixed c.fixed fa,fun x y e => fuse_same (c.twins x y e),fun k => ?_⟩
  have sub : link G f ≤ link G (fuse f a b) := fun _ _ l => ⟨l.1,fuse_same l.2⟩
  have r := ReflTransGen.mono sub k (f k) (c.path k)
  by_cases e : f k=b
  · have h : fuse f a b k=a := by simp [fuse,e]
    rw [e] at r
    rw [h]
    exact r.tail ⟨adj,fuse_at fa fb⟩
  rwa [show fuse f a b k=f k from ite_eq_right e]

variable [Fintype ι]

theorem symmetric (p : High G) (i j : ι) : shade G i j = shade G j i := by
  by_cases h : i=j
  · rw [h]
  rw [shade,shade,ite_eq_right h,ite_eq_right (Ne.symm h)]
  exact mirror p.pd i j

theorem starting (p : High G) : ∃ f, Contract G f ∧ pull G f = G := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [p.size];decide)
  let f := fun i => Function.invFun (shade G) (shade G i)
  have t (i) : shade G (f i) = shade G i := Function.apply_invFun_apply
  have d (i) : f (f i) = f i := congrArg (Function.invFun (shade G)) (t i)
  refine ⟨f,⟨d,fun i j eq => congrArg (Function.invFun (shade G)) eq,fun i => ?_⟩,?_⟩
  · refine ReflTransGen.single ⟨?_,(d i).symm⟩
    rw [←t i,shade,ite_eq_left rfl]
    norm_num
  ext i j
  by_cases h : i=j
  · subst j;rw [diag,p.diag];norm_num
  rw [off _ _ h,t,symmetric p,t,symmetric p,shade,ite_eq_right h]

theorem equal_fuse (p : High G) (fi : f i=a) (fj : f j=b) (ij : i ≠ j)
    (same : clone (pull G f) i j = pull G f) : pull G (fuse f a b) = pull G f := by
  rw [cloned ij,fi] at same
  have agree (k) : shade G a (f k) = shade G b (f k) := by
    have eq (l) := congrArg (fun M => shade M j l) same
    have h := eq i
    rw [shade_pull,shade_pull,Function.update_self,Function.update_of_ne ij,fi,fj] at h
    by_cases e : k=j
    · subst k
      rw [fj,symmetric p a b,←h]
      simp [shade]
    have u := eq k
    rw [shade_pull,shade_pull,Function.update_self,Function.update_of_ne e,fj] at u
    exact u
  have left (k l) : shade G (fuse f a b k) (f l) = shade G (f k) (f l) := by
    unfold fuse
    split
    · rename_i e
      rw [e,agree]
    rfl
  ext k l
  by_cases h : k=l
  · subst l;rw [diag,diag]
  rw [off _ _ h,off _ _ h]
  have right (r s) : shade G (f r) (fuse f a b s) = shade G (f r) (f s) := by
    rw [symmetric p,left,symmetric p]
  by_cases e : f k=b
  · have v : fuse f a b k=f i := by simp [fuse,e,fi]
    rw [v,right,fi,agree,e]
  rw [show fuse f a b k=f k from ite_eq_right e,right]

theorem merge (p : High G) (h : High (pull G f))
    (ne : f i ≠ f j) (adj : shade G (f i) (f j) ≠ -1) :
    pull G (fuse f (f i) (f j)) = pull G f ∨
    Ascent G f (f i) (f j) ∨ Ascent G f (f j) (f i) := by
  have ij : i ≠ j := fun e => ne (congrArg f e)
  have hh : pull G f i j ≠ -1 := by rw [off _ _ ij];exact adj
  rcases branch h ij hh with fixed|up|down
  · exact .inl (equal_fuse p rfl rfl ij fixed)
  · rw [cloned ij] at up
    exact .inr (.inl (force h rfl ne (by rw [symmetric p];exact adj) up))
  rw [cloned ij.symm] at down
  exact .inr (.inr (force h rfl ne.symm adj down))

end Global27.Hull
