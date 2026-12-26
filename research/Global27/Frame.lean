import Global27.Border

/-! # Correctness of every accumulated determinant, cofactor and prefix line -/
namespace Global27
open Matrix Exact
open scoped Matrix

variable {r n i j : ℕ} {g : Block}

def mat (g : Block) (r : ℕ) : Sq r := Matrix.of fun i j => cell g i j
def proj (x : Vec) (r : ℕ) : IVec r := fun i => x i
def value (g : Block) (r : ℕ) (x : Vec) := borderedValue (mat g r) (proj x r)

theorem total_fin (f : Vec) (r : ℕ) : total f r = ∑ i : Fin r, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction r with
  | zero => simp [total]
  | succ r ih => rw [total, ih, Finset.sum_range_succ]

theorem all_true {b : ℕ → Bool} : all r b = true ↔ ∀ i, i < r → b i = true := by
  simp [all]

theorem fetch_array (f : Vec) (hi : i < r) : fetch (array r f) i = f i := by
  simp only [fetch,array,List.getElem?_toArray,List.getElem?_map,List.getElem?_range hi]
  rfl

theorem entry_rows (f : ℕ → ℕ → ℤ) (hi : i < r) (hj : j < r) :
    entry (rows r f) i j = f i j := by
  simp only [entry,rows,List.getElem?_toArray,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some,List.getElem?_range hj]

theorem cell_block (f : ℕ → ℕ → ℤ) (hi : i < r) (hj : j < r) :
    cell (block r f) i j = f i j := by
  simp only [cell,block,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some,List.getElem?_range hj]

def slot (r : ℕ) : Pad r ≃ Fin (r+1) :=
  (Equiv.sumCongr (Equiv.refl _) (show Unit ≃ Fin 1 from
    ⟨fun _ => 0,fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim _ _⟩)).trans
      finSumFinEquiv

@[simp] theorem slot_inl (i : Fin r) : (slot r (.inl i)).val = i.val := rfl
@[simp] theorem slot_last : (slot r last).val = r := by simp [slot,last]

theorem mat_new (g : Block) (r : ℕ) (x : Vec) :
    (mat (new g r x) (r+1)).submatrix (slot r) (slot r) =
      border (mat g r) (proj x r) := by
  ext i j
  change cell (new g r x) (slot r i) (slot r j) = _
  rw [new,cell_block _ (slot r i).isLt (slot r j).isLt]
  rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;>
    simp only [attach,slot_inl,show (Sum.inr () : Pad r) = last by rfl,slot_last]
  all_goals simp [mat,proj,border]
  all_goals omega

structure Good (g : Block) (r : ℕ) : Prop where
  pd : (mat g r).PosDef
  sym : (mat g r)ᵀ = mat g r
  diag : ∀ i < r, cell g i i = 27

namespace Good

theorem pos (h : Good g r) : 0 < (mat g r).det := h.pd.det_pos

theorem down (h : Good g r) (le : n ≤ r) : Good g n := by
  have eq : mat g n = (mat g r).submatrix (Fin.castLE le) (Fin.castLE le) := rfl
  refine ⟨eq.symm ▸ h.pd.submatrix (Fin.castLE_injective le),?_,
    fun i hi => h.diag i (hi.trans_le le)⟩
  rw [eq,Matrix.transpose_submatrix,h.sym]

theorem step (h : Good g (r+1)) :
    (mat g (r+1)).submatrix (slot r) (slot r) =
      border (mat g r) (proj (chart g r) r) := by
  ext (i|⟨⟩) (j|⟨⟩)
  · rfl
  · change cell g i (slot r last) = cell g i r
    rw [slot_last]
  · have eq := congrArg (fun A : Sq (r+1) => A (slot r (.inl j)) (slot r last)) h.sym
    change cell g (slot r last) j = cell g j (slot r last) at eq
    change cell g (slot r last) j = cell g j r
    rw [eq,slot_last]
  · change cell g (slot r last) (slot r last) = 27
    rw [slot_last,h.diag _ (by omega)]

theorem step_det (h : Good g (r+1)) :
    (border (mat g r) (proj (chart g r) r)).det = (mat g (r+1)).det := by
  rw [← h.step,det_submatrix_equiv_self]

theorem step_value (h : Good g (r+1)) :
    value g r (chart g r) = (mat g (r+1)).det := by
  rw [← h.step_det,eval_border (h.down (Nat.le_succ r)).pos.ne']
  rfl

end Good

structure Valid (f : Frame) (g : Block) (r : ℕ) : Prop where
  det : f.det = (mat g r).det
  adj : ∀ i j : Fin r, entry f.adj i j = (mat g r).adjugate i j

variable {f : Frame}

theorem Valid.image (h : Valid f g r) (x : Vec) (i : Fin r) :
    f.image r x i = ((mat g r).adjugate *ᵥ proj x r) i := by
  rw [Frame.image,total_fin]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * x j) (h.adj i j)

theorem Valid.push_det (h : Valid f g r) (x : Vec) :
    (f.push r x).det = value g r x := by
  simp only [Frame.push,h.det,value,borderedValue]
  rw [total_fin]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg (x i * ·)
    ((fetch_array _ i.isLt).trans (h.image x i))

theorem Valid.push (h : Valid f g r) (p : Good g (r+1)) : Valid (f.push r (chart g r)) g (r+1) := by
  have good := p.down (Nat.le_succ r)
  have nz := good.pos.ne'
  have det := (h.push_det (chart g r)).trans p.step_value
  refine ⟨det,?_⟩
  let x := chart g r
  let v := proj x r
  let A := mat g r
  let B := border A v
  let u := array r (f.image r x)
  have iu (i : Fin r) : fetch u i = (A.adjugate *ᵥ v) i :=
    (fetch_array _ i.isLt).trans (h.image x i)
  have eq : (mat g (r+1)).adjugate.submatrix (slot r) (slot r) = B.adjugate := by
    rw [←Matrix.adjugate_submatrix_equiv_self,p.step]
  have sym : B.adjugateᵀ = B.adjugate := by
    rw [Matrix.adjugate_transpose,show Bᵀ=B from border_sym good.sym v]
  have atLast (i : Fin r) : B.adjugate (.inl i) last = -(A.adjugate *ᵥ v) i :=
    congrFun (eval_last nz v) i
  intro i j
  obtain ⟨a,rfl⟩ := (slot r).surjective i
  obtain ⟨b,rfl⟩ := (slot r).surjective j
  change _ = ((mat g (r+1)).adjugate.submatrix (slot r) (slot r)) a b
  rw [eq]
  let d := (f.push r x).det
  let q := fun i j => (d * entry f.adj i j + fetch u i * fetch u j)/f.det
  change entry (rows (r+1) (attach q r (fun i => -(fetch u i)) f.det))
    (slot r a) (slot r b) = _
  rw [entry_rows _ (slot r a).isLt (slot r b).isLt]
  rcases a with a|⟨⟩ <;> rcases b with b|⟨⟩
  · rw [attach,slot_inl,slot_inl,ite_eq_right a.isLt.ne,ite_eq_right b.isLt.ne]
    unfold q
    have ed : d = B.det := det.trans p.step_det.symm
    rw [h.adj,iu,iu,h.det,ed]
    exact Int.ediv_eq_of_eq_mul_right nz (update_cofactor nz good.sym v a b).symm
  · change attach q r (fun i => -(fetch u i)) f.det (slot r (.inl a)) (slot r last) = _
    rw [attach,slot_last,slot_inl,ite_eq_right a.isLt.ne,ite_eq_left rfl,iu]
    exact (atLast a).symm
  · change attach q r (fun i => -(fetch u i)) f.det (slot r last) (slot r (.inl b)) =
      B.adjugateᵀ (.inl b) last
    rw [attach,slot_last,slot_inl,ite_eq_left rfl,ite_eq_right b.isLt.ne,iu,sym,atLast]
  · change attach q r (fun i => -(fetch u i)) f.det (slot r last) (slot r last) =
      B.adjugate last last
    rw [attach,slot_last,ite_eq_left rfl,ite_eq_left rfl,h.det]
    exact (corner_cofactor A v).symm

theorem setup_valid (h : Good g r) : Valid (setup g r) g r := by
  induction r with
  | zero => exact ⟨det_isEmpty.symm,fun i => Fin.elim0 i⟩
  | succ r ih => exact (ih (h.down (Nat.le_succ r))).push h

end Global27
