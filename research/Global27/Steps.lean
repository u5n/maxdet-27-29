import Global27.Frame

/-! # Prefix condensation and full greedy-deletion checks -/
namespace Global27
open Matrix Exact
open scoped Matrix

variable {g : Block} {r i : ℕ} {x y : Vec}

theorem setup_size (g : Block) (r : ℕ) : (setup g r).lines.size = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [setup,Frame.push,Array.size_push,ih]

theorem setup_row (hi : i < r) :
    (setup g r).row i = ⟨(setup g i).det, (setup g (i+1)).det,
      array i ((setup g i).image i (chart g i))⟩ := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases eq : i = r
    · subst i
      simp only [Frame.row,setup,Frame.push,Array.getElem?_push,setup_size,↓reduceIte]
      rfl
    have h := ih (by omega)
    unfold Frame.row at h ⊢
    rw [setup,Frame.push,Array.getElem?_push,setup_size,ite_eq_right eq]
    exact h

theorem reindex_value {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℤ) (v : β → ℤ) :
    borderedValue (A.submatrix e e) (v ∘ e) = borderedValue A v := by
  rw [borderedValue,borderedValue,det_submatrix_equiv_self,
    Matrix.adjugate_submatrix_equiv_self]
  congr 1
  unfold dotProduct
  refine Fintype.sum_equiv e _ _ fun i => ?_
  change v (e i) * _ = v (e i) * _
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem value_succ (p : Good g (i+1)) (x : Vec) :
    (mat g i).det * value g (i+1) x =
    (mat g (i+1)).det * value g i x -
      ((mat g i).det * x i - ((mat g i).adjugate *ᵥ proj (chart g i) i) ⬝ᵥ proj x i)^2 := by
  have q := p.down (Nat.le_succ i)
  have align : proj x (i+1) ∘ (slot i) = join (proj x i) (x i) := by
    ext (k|⟨⟩)
    · rfl
    change x (slot i last) = x i
    rw [slot_last]
  unfold value
  rw [← reindex_value (slot i),p.step,align,update_form q.pos.ne' q.sym,p.step_det]

theorem value_zero (g : Block) (x : Vec) : value g 0 x = 27 := by
  simp [value,borderedValue,det_isEmpty,dotProduct]

theorem value_le (h : Good g r) (hi : i ≤ r) (x : Vec) :
    value g r x * (mat g i).det ≤ value g i x * (mat g r).det := by
  induction r with
  | zero => rw [show i = 0 by omega]
  | succ r ih =>
    by_cases same : i=r+1
    · rw [same]
    have hp := h.down (Nat.le_succ r)
    have prev := ih hp (by omega)
    have one : (mat g r).det * value g (r+1) x ≤
        (mat g (r+1)).det * value g r x := by
      rw [value_succ h]
      exact sub_le_self _ (sq_nonneg _)
    apply le_of_mul_le_mul_left _ hp.pos
    calc
      _ = (mat g r).det * value g (r+1) x * (mat g i).det := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right one (h.down hi).pos.le
      _ = (value g r x * (mat g i).det) * (mat g (r+1)).det := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right prev h.pos.le
      _ = _ := by ring

theorem step_value (h : Good g r) (hi : i < r)
    (same : ∀ k ≤ i, y k = x k) :
    ((setup g r).row i).step i y (value g i x) = value g (i+1) x := by
  have p := h.down (Nat.le_of_lt hi)
  have q := h.down (Nat.succ_le_of_lt hi)
  rw [setup_row hi,Line.step]
  dsimp only
  rw [(setup_valid p).det,(setup_valid q).det,same i le_rfl,total_fin]
  have eq : (∑ k : Fin i, fetch (array i ((setup g i).image i (chart g i))) k * y k) =
      ((mat g i).adjugate *ᵥ proj (chart g i) i) ⬝ᵥ proj x i := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fetch_array _ k.isLt, (setup_valid p).image,same k k.isLt.le]
    rfl
  rw [eq]
  exact Int.ediv_eq_of_eq_mul_right p.pos.ne' (value_succ q x).symm

theorem top_test (h : Good g r) (same : ∀ k < r, y k = x k)
    (top : ∀ i : Fin r,
      (border (mat g r) (proj x r)).adjugate (.inl i) (.inl i) ≤ (mat g r).det) :
    (setup g r).top r y (value g r x) = true := by
  have v := setup_valid h
  have e : proj y r = proj x r := funext fun i => same i i.isLt
  rw [Frame.top,all_true]
  intro i hi
  let u : Fin r := ⟨i,hi⟩
  rw [decide_eq_true_eq,v.det,show entry _ i i = _ from v.adj u u,
      show Frame.image _ _ y i = _ from v.image y u,e,
      show value g r x = _ from (eval_border h.pos.ne' (proj x r)).symm,
      ←update_diag h.pos.ne' h.sym,sq]
  exact mul_le_mul_of_nonneg_left (top u) h.pos.le

end Global27
