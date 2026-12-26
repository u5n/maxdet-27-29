import Cover.Divide
import Cover.Words

/-!
# Early rejection using a run on the empty columns

If the first f columns are empty and a run reaches its critical
width, every pair of identical columns must receive the same Sprint.digit.
The argument applies to either omitted row, before the other row
has been examined. The representative need not be canonical.
-/
namespace Upper29.Cover.Ends
open Exact Matrix Global29 Sprint

variable {a : Gate} {g : Raw} {X : Sq 29} {R : FSet} {j : I}
    {w : Fin 27 → I} {b : Input}

def Bound (a : Gate) (g : Raw) (b : Input) :=
  a.force (tag b a.f) = true → ∀ i < 27, ∀ k < 27, g.col i=g.col k → b i=b k

theorem ordered (h : Page.Cap g b 27) (small : a.f ≤ 26)
    (zero : ∀ i < a.f, g.col i = []) {i k : ℕ} (lo : i ≤ k) (hi : k < a.f) :
    b k ≤ b i := by
  induction k,lo using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ((h (k+1) (by omega)).2.2 (by omega) ?_).trans (ih (by omega))
    exact (zero k (by omega)).trans (zero (k+1) hi).symm

theorem run_on (h : Page.Cap g b 27) (pos : 1 < a.run)
    (small : a.f ≤ 26) (zero : ∀ i < a.f, g.col i=[])
    (hit : a.force (tag b a.f) = true) :
    ∃ u, u+a.run ≤ a.f ∧ ∀ t < a.run, b (u+t)=b u := by
  simp only [Gate.force,Bool.and_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq] at hit
  obtain ⟨_,i,lt,eq⟩ := hit
  rw [read h (by omega) (by omega),read h (by omega) (by omega)] at eq
  let u := a.f-(i+a.run)
  have d : b (a.f-1-i)=b u := by
    have ex := (digit_spec (i:=a.f-1-i) h (by omega)).1
    have ey := (digit_spec (i:=u) h (by unfold u;omega)).1
    rw [show a.f-1-(i+a.run-1)=u by unfold u;omega] at eq
    omega
  have span : u+a.run ≤ a.f := by unfold u;omega
  refine ⟨u,span,fun t lt => le_antisymm (ordered h small zero (by omega) (by omega)) ?_⟩
  rw [← d]
  apply ordered h small zero <;> unfold u at * <;> omega

theorem bound (ok : a.check g = true) (fit : Fits X) (new : j ∉ R)
    (place : Place (gram X) R (g.mat 27) w) (h : Page.Cap g b 27)
    (x : row (gram X) w j = values b 27) : Bound a g b := by
  intro hit i hi l hl same
  by_contra split
  simp only [Gate.check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    every_iff] at ok
  have nonzero : a.f ≠ 0 := by
    simp only [Gate.force,Bool.and_eq_true,bne_iff_ne] at hit
    exact hit.1
  obtain ⟨⟨⟨pos,_,small,lim⟩,zero⟩,works⟩ := ok.resolve_left nonzero
  obtain ⟨u,span,run⟩ := run_on h pos small zero hit
  let t : Fin a.run → Fin 27 := fun p => ⟨u+p.val,by omega⟩
  let r : Fin 27 := ⟨u,by omega⟩
  have blank (p : Fin a.run) : g.col (t p).val=[] := zero _ (by simp only [t]; omega)
  have blankr : g.col r.val=[] := zero u (by omega)
  let U := Finset.univ.image (w ∘ t)
  have size : U.card=a.run := by
    have inj : Function.Injective (w ∘ t) := by
      intro p q eq
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (place.inj eq)))
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have sub : U ⊆ R := by
    intro i mem
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp mem
    exact place.mem _
  have upper : height (defect X) U (insert j R) ≤ 1 := by
    apply single_class (w r)
    intro i mem v hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp mem
    change defect X (w (t p)) v = _
    rcases Finset.mem_insert.mp hv with rfl|old
    · rw [incident place new x,incident place new x]
      simp only [t,r,run p.val p.isLt]
    exact old_same place ((blank p).trans blankr.symm) _ old
  have lower : a.k+1 ≤ height (defect X) R R :=
    (TrialRows.read (m:=a.mark) (by change 0 < 27;decide) (zero 0 (by omega)) works).lower place
  have inc := gained place new x (i:=⟨i,hi⟩) (l:=⟨l,hl⟩) same split
  have anchor := actual_anchor place sub r blankr
  have z := fit.strict (sub.trans (Finset.subset_insert j R)) anchor (by omega) (by omega)
  rw [score,size] at z
  unfold Mark.grade at lim
  omega

theorem Bound.same (ok : a.check g = true) (h : Page.Cap g b 27)
    (guard : Bound a g b) (hit : a.force (tag b a.f) = true) :
    a.same (tag b a.f) = true := by
  simp only [Gate.check,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    every_iff] at ok
  have nz : a.f ≠ 0 := by
    simp only [Gate.force,Bool.and_eq_true,bne_iff_ne] at hit
    exact hit.1
  obtain ⟨⟨⟨_,_,small,_⟩,zero⟩,_⟩ := ok.resolve_left nz
  rw [Gate.same,beq_iff_eq,read h (by omega) (by omega),read h (by omega) (by omega)]
  unfold Sprint.digit
  rw [guard hit (a.f-1-0) (by omega) (a.f-1-(a.f-1)) (by omega)
    ((zero _ (by omega)).trans (zero _ (by omega)).symm)]

end Upper29.Cover.Ends
