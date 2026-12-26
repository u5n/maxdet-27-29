import Panel25.Basis
import Order29.Panel.Bound

/-!
# Full determinant versus the four-dimensional projected determinant
-/
namespace Panel25
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {i j : I} {p q r : Row}

theorem Full.volume (h : Full X T j) (nz : X.det ≠ 0) :
    vol (gram X) T = 53*28^24 := by
  have pl : DoublePanel.Panel X T := by
    intro i hi j hj ne
    rw [h.plain i hi j hj ne,abs_one]
  obtain ⟨Y,sy,_,_,c,flat⟩ := DoublePanel.prepare h.signs nz pl
  have e := Flat.exact_volume c flat (by decide)
  have same : vol (gram X) T = vol (gram Y) T := by
    unfold vol
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply,ix]
    by_cases q : i.val = j.val
    · rw [q,gram_diag h.signs,gram_diag sy]
    rw [h.plain _ i.property _ j.property q,flat _ i.property _ j.property q]
  rw [same]
  rw [h.size] at e
  norm_num [Flat.P,Flat.B] at e ⊢
  omega

def tag (e : ↥(Tᶜ) ≃ Fin 4) (i : Fin 4) := (e.symm i).val

theorem fresh (e : ↥(Tᶜ) ≃ Fin 4) (a : Fin 4) : tag e a ∉ T :=
  Finset.mem_compl.mp (e.symm a).property

def fillRows (X : Sq 29) (e : ↥(Tᶜ) ≃ Fin 4) (A : Fin 4 → Row) : Sq 29 :=
  Matrix.of fun i k => if hi : i ∈ Tᶜ then A (e ⟨i,hi⟩) k else X i k

theorem fill_same (e : ↥(Tᶜ) ≃ Fin 4) (A : Fin 4 → Row) (hi : i ∈ T) :
    fillRows X e A i = X i := by
  funext k
  simp [fillRows,hi]

theorem fill_tag (e : ↥(Tᶜ) ≃ Fin 4) (A : Fin 4 → Row) (a : Fin 4) :
    fillRows X e A (tag e a) = A a := by
  funext k
  have q : tag e a ∈ Tᶜ := (e.symm a).property
  simp only [fillRows,Matrix.of_apply,dite_eq_left q]
  change A (e (e.symm a)) k = _
  rw [Equiv.apply_symm_apply]

theorem triangular (e : ↥(Tᶜ) ≃ Fin 4) (B : Sq 29)
    (z : ∀ i ∈ T, ∀ a, B i (tag e a) = 0) :
    B.det = vol B T * (B.submatrix (tag e) (tag e)).det := by
  have inj : Function.Injective (tag e) := Subtype.val_injective.comp e.symm.injective
  have covers (i) : (∃ a, tag e a = i) ↔ i ∈ Tᶜ := by
    constructor
    · rintro ⟨a,rfl⟩
      exact (e.symm a).property
    intro hi
    exact ⟨e ⟨i,hi⟩,by simp [tag]⟩
  have eq := fringe_eq B T Finset.univ (tag e) (fresh e) inj (fun a => by
    rw [covers,Finset.mem_compl]
    exact iff_of_true (Finset.mem_univ _) (em _))
  have block : B.submatrix (Sum.elim (ix (s:=T)) (tag e)) (Sum.elim (ix (s:=T)) (tag e)) =
      Matrix.fromBlocks (B.submatrix ix ix) 0 (B.submatrix (tag e) (ix (s:=T)))
        (B.submatrix (tag e) (tag e)) := by
    ext a b
    cases a with
    | inl u =>
      cases b with
      | inl => rfl
      | inr v => exact z _ u.property v
    | inr => cases b <;> rfl
  rw [fringe,vol_all] at eq
  rw [← eq,block,Matrix.det_fromBlocks_zero₁₂]
  rfl

theorem evaluate (e : ↥(Tᶜ) ≃ Fin 4) (A : Fin 4 → Row)
    (ker : ∀ i ∈ T, ∀ a, X i ⬝ᵥ A a = 0) (Y : Sq 29) (same : ∀ i ∈ T, Y i = X i) :
    Y.det * (fillRows X e A).det = vol (gram X) T *
      (dots (fun a => Y (tag e a)) A).det := by
  let W := fillRows X e A
  have ent (i : I) (a : Fin 4) : (Y * Wᵀ) i (tag e a) = Y i ⬝ᵥ A a := by
    change Y i ⬝ᵥ W (tag e a) = _
    rw [show W (tag e a) = _ from fill_tag _ _ _]
  have z (i : I) (hi : i ∈ T) (a : Fin 4) : (Y * Wᵀ) i (tag e a) = 0 := by
    rw [ent,same _ hi,ker _ hi a]
  have v : vol (Y * Wᵀ) T = vol (gram X) T := by
    unfold vol
    congr 1
    ext i j
    change Y i.val ⬝ᵥ W j.val = X i.val ⬝ᵥ X j.val
    rw [same _ i.property,show W j.val = X j.val from fill_same e A j.property]
  have b : (Y * Wᵀ).submatrix (tag e) (tag e) = dots (fun a => Y (tag e a)) A := by
    ext i j
    exact ent _ _
  have k := triangular e _ z
  rw [det_mul,det_transpose,v,b] at k
  exact k

def four (R : Fin 4 → V) := vol4 (R 0) (R 1) (R 2) (R 3)

theorem table_det (R : Fin 4 → V) : (table R).det = four R := by
  have eq : R = ![R 0,R 1,R 2,R 3] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg (fun f => (table f).det) eq).trans (vol_det _ _ _ _)

theorem Finish.gram_id (f : Finish X T j p q r) (h : Full X T j)
    (e : ↥(Tᶜ) ≃ Fin 4) (nz : X.det ≠ 0) :
    X.det^2 = 28^20 * (8 * four (fun a => proj X T j p q r (X (tag e a))))^2 := by
  let A := basis X T j p q r
  let W := fillRows X e A
  have ker (i) (hi : i ∈ T) : ∀ a, X i ⬝ᵥ A a = 0 := f.null h hi
  have c := evaluate e A ker X (fun _ _ => rfl)
  have d := evaluate e A ker W (fun _ hi => fill_same e A hi)
  have sw : (fun a => W (tag e a)) = A := funext (fill_tag e A)
  rw [sw] at d
  have sign : ∀ i, Signed (X (tag e i)) := fun i => h.signs (tag e i)
  unfold A at c d
  rw [f.dot_det h _ sign,table_det,h.volume nz] at c
  rw [f.norm_det h,h.volume nz] at d
  change W.det * W.det = _ at d
  change X.det * W.det = _ at c
  have t : X.det^2 * (W.det * W.det) =
      (53*28^24 * (8 * four (fun a => proj X T j p q r (X (tag e a)))))^2 := by
    rw [← c]
    ring
  rw [d] at t
  norm_num at t ⊢
  linarith only [t]

end Panel25
