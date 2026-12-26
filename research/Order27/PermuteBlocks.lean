import Order27.Boxes

/-! # The block permutation action

Permutations of equal-sized blocks and arbitrary permutations inside
each block preserve the entire matrix, including the rank-one subtraction.
All equivalences here act simultaneously on rows and columns.
-/
namespace Order27.Four
open Matrix
open Extensions (head tail Orbit face_orbit)

variable {r : ℕ} {L : List ℕ}

def Same (L : List ℕ) (x y : Fin L.sum → ℚ) :=
  ∃ e : Equiv.Perm (Fin L.sum), (packed 6 L).submatrix e e = packed 6 L ∧ x ∘ e = y

theorem Same.refl (x : Fin L.sum → ℚ) : Same L x x := ⟨Equiv.refl _,rfl,rfl⟩

theorem Same.trans {x y z : Fin L.sum → ℚ} (a : Same L x y) (b : Same L y z) :
    Same L x z := by
  obtain ⟨e,he,rfl⟩ := a
  obtain ⟨f,hf,rfl⟩ := b
  refine ⟨f.trans e,?_,rfl⟩
  exact (congrArg (fun M : Mat (Fin L.sum) => M.submatrix f f) he).trans hf

theorem Same.letters {x y : Fin L.sum → ℚ} (a : Same L x y) (h : Letters x) :
    Letters y := by
  obtain ⟨e,_,rfl⟩ := a
  exact h.comp e

theorem Same.orbit {x y : Fin L.sum → ℚ} (a : Same L x y) :
    Orbit (face (model 6 L) x 27) (face (model 6 L) y 27) := by
  obtain ⟨e,he,rfl⟩ := a
  apply face_orbit
  ext i j
  simp only [model,submatrix_apply,Matrix.sub_apply,ones_entry]
  exact congrArg (fun M => M i j - 1) he

theorem Same.cons {x y : Fin (r::L).sum → ℚ}
    (a : Equiv.Perm (Fin r)) (ea : head r L x ∘ a = head r L y)
    (rest : Same L (tail r L x) (tail r L y)) : Same (r::L) x y := by
  obtain ⟨b,hb,eb⟩ := rest
  let d := divide r L
  let s := Equiv.sumCongr a b
  let e := d.trans (s.trans d.symm)
  have main : (join (dense 6 (Fin r)) (packed 6 L)).submatrix s s =
      join (dense 6 (Fin r)) (packed 6 L) := by
    change (fromBlocks (dense 6 _) 0 0 (packed 6 L)).submatrix (Sum.map a b) (Sum.map a b) = _
    rw [fromBlocks_submatrix_sumMap,dense_reindex,hb]
    rfl
  refine ⟨e,?_,?_⟩
  · ext i j
    have eq := congrArg (fun M => M (d i) (d j)) main
    simp only [packed,submatrix_apply,e,Equiv.trans_apply,d,Equiv.apply_symm_apply]
    exact eq
  · funext i
    obtain ⟨i,rfl⟩ := d.symm.surjective i
    simp only [Function.comp_apply,e,Equiv.trans_apply,Equiv.apply_symm_apply]
    rcases i with i|i
    · exact congrFun ea i
    · exact congrFun eb i

theorem same_of_digits {x y : Fin L.sum → ℚ} (hx : Letters x) (hy : Letters y)
    (eq : digits L x = digits L y) : Same L x y := by
  induction L with
  | nil => exact ⟨Equiv.refl _,rfl,funext (fun i => Fin.elim0 i)⟩
  | cons r L ih =>
    simp only [digits,List.cons.injEq] at eq
    obtain ⟨a,ea⟩ := same_permutation hx.head hy.head eq.1
    exact Same.cons a ea (ih hx.tail hy.tail eq.2)

def paste (r : ℕ) (L : List ℕ) (x : Fin r → ℚ) (y : Fin L.sum → ℚ) :
    Fin (r::L).sum → ℚ := Sum.elim x y ∘ (divide r L)

@[simp]
theorem head_paste (x : Fin r → ℚ) (y : Fin L.sum → ℚ) :
    head r L (paste r L x y) = x := by
  ext i
  change Sum.elim x y ((divide r L) ((divide r L).symm (.inl i))) = _
  rw [(divide r L).apply_symm_apply]
  rfl

@[simp]
theorem tail_paste (x : Fin r → ℚ) (y : Fin L.sum → ℚ) :
    tail r L (paste r L x y) = y := by
  ext i
  change Sum.elim x y ((divide r L) ((divide r L).symm (.inr i))) = _
  rw [(divide r L).apply_symm_apply]
  rfl

def twoBlocks (r : ℕ) (L : List ℕ) :
    Fin (r::r::L).sum ≃ Fin r ⊕ Fin r ⊕ Fin L.sum :=
  (divide r (r::L)).trans (Equiv.sumCongr (Equiv.refl _) (divide r L))

def interchange (r : ℕ) (L : List ℕ) : Equiv.Perm (Fin r ⊕ Fin r ⊕ Fin L.sum) :=
  let f : Fin r ⊕ Fin r ⊕ Fin L.sum → Fin r ⊕ Fin r ⊕ Fin L.sum :=
    Sum.elim (fun i => .inr (.inl i)) (Sum.elim Sum.inl (fun i => .inr (.inr i)))
  ⟨f,f,by rintro (i|i|i) <;> rfl, by rintro (i|i|i) <;> rfl⟩

def swapBlocks (r : ℕ) (L : List ℕ) : Equiv.Perm (Fin (r::r::L).sum) :=
  (twoBlocks r L).trans ((interchange r L).trans (twoBlocks r L).symm)

theorem two_blocks_packed (r : ℕ) (L : List ℕ) :
    let d := (twoBlocks r L).symm
    let B := dense 6 (Fin r)
    (packed 6 (r::r::L)).submatrix d d = join B (join B (packed 6 L)) := by
  ext (i|i|i) (j|j|j) <;>
    simp only [packed,submatrix_apply,twoBlocks,Equiv.symm_trans_apply,Equiv.sumCongr_symm,
      Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,Equiv.apply_symm_apply,join,
      fromBlocks_apply₂₂] <;> rfl

theorem swap_same (x : Fin (r::r::L).sum → ℚ) : Same (r::r::L) x (x ∘ swapBlocks r L) := by
  let d := twoBlocks r L
  let s := interchange r L
  have eq := two_blocks_packed r L
  let B := dense 6 (Fin r)
  have preserve : (join B (join B (packed 6 L))).submatrix s s = join B (join B (packed 6 L)) := by
    ext (i|i|i) (j|j|j) <;> rfl
  refine ⟨swapBlocks r L,?_,rfl⟩
  ext i j
  obtain ⟨i,rfl⟩ := d.symm.surjective i
  obtain ⟨j,rfl⟩ := d.symm.surjective j
  have t := congrArg (fun M : Mat _ => M.submatrix s s) eq
  rw [preserve,← eq] at t
  change packed 6 (r::r::L) (d.symm (s (d (d.symm i)))) (d.symm (s (d (d.symm j)))) = _
  rw [d.apply_symm_apply,d.apply_symm_apply]
  exact congrArg (fun M => M i j) t

theorem swap_digits (x : Fin (r::r::L).sum → ℚ) :
    digits (r::r::L) (x ∘ swapBlocks r L) =
      box (head r L (tail r (r::L) x)) :: box (head r (r::L) x) ::
        digits L (tail r L (tail r (r::L) x)) := by
  let y := x ∘ swapBlocks r L
  have a : head r (r::L) y = head r L (tail r (r::L) x) := by
    ext i
    simp only [head,tail,y,Function.comp_apply,swapBlocks,twoBlocks,
      Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  have b : head r L (tail r (r::L) y) = head r (r::L) x := by
    ext i
    simp only [head,tail,y,Function.comp_apply,swapBlocks,twoBlocks,
      Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.sumCongr_apply,Sum.map_inr]
    rfl
  have c : tail r L (tail r (r::L) y) = tail r L (tail r (r::L) x) := by
    ext i
    simp only [tail,y,Function.comp_apply,swapBlocks,twoBlocks,
      Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.sumCongr_apply,Sum.map_inr]
    rfl
  change digits _ y = _
  rw [digits,digits,a,b,c]

end Order27.Four
