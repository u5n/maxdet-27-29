import Global27.Coarsen

/-! # Arbitrary clique partitions can be respected

Edges are the pairs whose Gram entries differ from −1. A colouring
here is a partition into cliques. First merge *within* each colour,
then climb to the clustered locus without splitting any colour.
-/
namespace Global27.Hull
open Order27
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
    {f g : ι → ι} {G : Mat ι} {i j a b : ι} {u : ι → β}

def Cliques (G : Mat ι) (u : ι → β) := ∀ i j, i ≠ j → u i=u j → G i j ≠ -1

theorem initial (p : High G) : pull G id = G := by
  ext i j
  by_cases h : i=j
  · subst j;rw [diag,p.diag];norm_num
  rw [off _ _ h,shade,id_eq,id_eq,ite_eq_right h]

omit [Fintype ι] in
theorem same_colour (pres : ∀ k, u (f k) = u k) (eq : u i=u j) :
    ∀ k, u (fuse f (f i) (f j) k) = u k := by
  intro k
  unfold fuse
  split
  · rename_i e
    exact (pres i).trans (eq.trans ((pres j).symm.trans ((congrArg u e).symm.trans (pres k))))
  exact pres k

theorem colour_step (p : High G) (h : High (pull G f))
    (c : Cliques G u) (pres : ∀ i, u (f i) = u i)
    (eq : u i=u j) (ne : f i ≠ f j) :
    ∃ g, High (pull G g) ∧ (pull G f).det ≤ (pull G g).det ∧
      (labels g).card < (labels f).card ∧ ∀ k, u (g k)=u k := by
  have edge : shade G (f i) (f j) ≠ -1 := by
    rw [shade,ite_eq_right ne]
    exact c _ _ ne (by rw [pres,pres,eq])
  rcases merge p h ne edge with r|r|r
  · exact ⟨_,by rwa [r],(congrArg Matrix.det r.symm).le,
      drop_label rfl rfl ne,same_colour pres eq⟩
  · exact ⟨_,r.1,(r.lt h rfl).le,drop_label rfl rfl ne,same_colour pres eq⟩
  exact ⟨_,r.1,(r.lt h rfl).le,drop_label rfl rfl ne.symm,same_colour pres eq.symm⟩

theorem collapse (p : High G) (h : High (pull G f))
    (c : Cliques G u) (pres : ∀ i, u (f i) = u i) :
    ∃ g, High (pull G g) ∧ (pull G f).det ≤ (pull G g).det ∧
      (∀ i, u (g i)=u i) ∧ ∀ i j, u i=u j → g i=g j := by
  generalize e : (labels f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases done : ∀ i j, u i=u j → f i=f j
    · exact ⟨_,h,le_rfl,pres,done⟩
    push Not at done
    obtain ⟨i,j,eq,ne⟩ := done
    obtain ⟨g,q,d,lt,m⟩ := colour_step p h c pres eq ne
    obtain ⟨r,t,l,w,v⟩ := ih _ (lt.trans_eq e) q m rfl
    exact ⟨r,t,d.trans l,w,v⟩

theorem coloured (p : High G) (c : Cliques G u) :
    ∃ g, High (pull G g) ∧ Free G g ∧ G.det ≤ (pull G g).det ∧
      ∀ i j, u i=u j → g i=g j := by
  have start : High (pull G id) := (initial p).symm ▸ p
  obtain ⟨h,q,d,_,v⟩ := collapse p start c (fun _ => rfl)
  rw [initial p] at d
  obtain ⟨f,t,l⟩ := coarsen q
  have eq : pull G (h ∘ f) = pull (pull G h) f := by
    ext i j
    by_cases e : i=j
    · subst j;rw [diag,diag]
    rw [off _ _ e,off _ _ e,shade_pull];rfl
  have free : Free G (h ∘ f) := by
    intro i j ne
    have a : f i ≠ f j := fun e => ne (congrArg h e)
    have r := t.free i j a
    rw [off _ _ a,shade,ite_eq_right (show h (f i) ≠ h (f j) from ne)] at r
    exact r
  refine ⟨h ∘ f,eq.symm ▸ t.high,free,?_,?_⟩
  · rw [eq];exact d.trans l
  intro i j same
  exact congrArg h (t.twins i j (funext (fun k => by rw [shade_pull,shade_pull,v i j same])))

end Global27.Hull
