import Global27.Path

/-! # Exact determinant test on the final two borders -/
namespace Global27
open Matrix Exact
open scoped Matrix

variable {r d : ℕ} {g : Block} {G : Sq 27} {s : Set27} {f : Fin r → I} {i j : I}
    {busy : Bool} {a b : Choice} {x y : Vec}

theorem Fits.value_exact (h : Fits g r x busy a) : a.val = value g r a.x := by
  have e : proj a.x r = proj x r := funext fun i => h.same i i.isLt
  rw [h.val,value,value,e]

theorem proj_tab (x : Vec) (t : ℤ) (r : ℕ) :
    proj (tab x r t) (r+1) ∘ (slot r) = join (proj x r) t := by
  ext (i|⟨⟩)
  · change tab x r t i = x i
    rw [tab,ite_eq_right i.isLt.ne]
  change tab x r t (slot r last) = t
  rw [slot_last,tab,ite_eq_left rfl]

theorem tab_add (i : I) (hb : proj b.x r = row G f j) :
    proj (tab b.x r (G i j)) (r+1) = row G (add f i) j := by
  ext k
  obtain ⟨t,rfl⟩ := (slot r).surjective k
  change (proj (tab b.x r (G i j)) (r+1) ∘ (slot r)) t = _
  rw [proj_tab,hb]
  simp only [row,add,Function.comp_apply,Equiv.symm_apply_apply]
  cases t with
  | inl => rfl
  | inr u => cases u; rfl

theorem result_eq (good : Good g r) (x : a.val = value g r a.x) (y : b.val = value g r b.x)
    (t : ℤ) : result g r a b t = value (new g r a.x) (r+1) (tab b.x r t) := by
  have v := setup_valid good
  have sum : total (fun i => (setup g r).image r a.x i * b.x i) r =
      ((mat g r).adjugate *ᵥ proj a.x r) ⬝ᵥ proj b.x r := by
    rw [total_fin]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * b.x i) (v.image a.x i)
  have e : a.val = (border (mat g r) (proj a.x r)).det := by
    rw [eval_border good.pos.ne',x]
    rfl
  unfold result
  dsimp only
  rw [v.det,sum,e,y]
  apply Int.ediv_eq_of_eq_mul_right good.pos.ne'
  unfold value
  rw [← reindex_value (slot r),mat_new,proj_tab,update_form good.pos.ne' good.sym]

theorem Place.last_two (h : Place G s (mat g r) f) (c : Candidate G d)
    (hi : i ∉ s) (hj : j ∉ s) (ne : i ≠ j) (full : insert j (insert i s) = Finset.univ)
    (x : Fits g r (column G f i) (used g r) a)
    (y : Fits g r (column G f j) a.busy b) :
    (∃ w, Place G Finset.univ (mat (finish g r a b (G i j)) (r+2)) w) ∧
      result g r a b (G i j) = G.det := by
  have first := h.extend c hi x.col
  have fresh : j ∉ insert i s := by simp [hj,ne.symm]
  have both := first.extend c fresh (tab_add i y.col)
  rw [full] at both
  refine ⟨⟨_,both⟩,?_⟩
  rw [result_eq (h.good c) x.value_exact y.value_exact]
  have eq : proj (tab b.x r (G i j)) (r+1) = proj (column G (add f i) j) (r+1) := by
    rw [tab_add i y.col,proj_col]
  have endvol := first.value_col c fresh
  rw [full,vol_all] at endvol
  exact (congrArg (borderedValue (mat (new g r a.x) (r+1))) eq).trans endvol

theorem possible_true (c : Candidate G d) (high : cut < G.det) : possible G.det = true := by
  have sq : G.det.natAbs = d^2 := by rw [c.square,Int.natAbs_pow,Int.natAbs_natCast]
  simpa [possible,sq,Nat.sqrt_eq'] using high

end Global27
