import Order27.Fischer
import Order27.SingleTests

/-! # Disjoint negative exceptions over a clustered complement are impossible -/
namespace Order27.Forced
open Matrix
open Extensions (Ordinary)
variable {L : List ℕ} {x y u v : Fin L.sum → ℚ}

noncomputable def side (L : List ℕ) (x y : Fin L.sum → ℚ) :=
  corner (27-form L x x) (-5-form L x y) (27-form L y y)

theorem side_det : (side L x y).det = testScore L x y := by
  rw [det_fin_two,testScore,score,sq]
  rfl

theorem side_axis (c : Core L) (hx : Ordinary x) (hy : Ordinary y)
    (p : (side L x y).PosDef) : Axis L x y := by
  refine ⟨c,hx,hy,sub_pos.mp (p.diag_pos (i:=0)),sub_pos.mp (p.diag_pos (i:=1)),?_⟩
  rw [← side_det]
  exact p.det_pos

theorem joint_impossible (c : Core L) (size : L.sum = 23)
    (hx : Ordinary x) (hy : Ordinary y) (hu : Ordinary u) (hv : Ordinary v)
    {E : Mat (Fin 2)} {e : ℚ} (letters : e = -1 ∨ e = 3) (eq : E 0 0 = e-form L x u)
    (p : (fromBlocks (side L x y) E Eᵀ (side L u v)).PosDef)
    (b : 256*(floor:ℚ) ≤ (d (P L) (M L):ℚ)*
      (fromBlocks (side L x y) E Eᵀ (side L u v)).det) : False := by
  have a : (side L x y).PosDef := p.submatrix Sum.inl_injective
  have f : (side L u v).PosDef := p.submatrix Sum.inr_injective
  have base := b.trans (mul_le_mul_of_nonneg_left (fischer a f p) c.d_pos.le)
  rw [side_det,side_det,← mul_assoc] at base
  apply impossible_two size (side_axis c hx hy a) (side_axis c hu hv f) base letters
  intro h k gap
  rw [← eq] at gap
  have cap := mul_le_mul_of_nonneg_left (fischer_loss a f p h k gap) c.d_pos.le
  rw [side_det,side_det] at cap
  linarith only [cap,b]

abbrev FourPts := Fin 2 ⊕ Fin 2

theorem two_disjoint (c : Core L) (size : L.sum = 23)
    {X : Matrix (Fin L.sum) FourPts ℚ} {F : Mat FourPts}
    (ordinary : ∀ k, Ordinary (X.col k))
    (p : High (fromBlocks (model 6 L) X Xᵀ F))
    (left : F (.inl 0) (.inl 1) = -5)
    (right : F (.inr 0) (.inr 1) = -5)
    (cross : F (.inl 0) (.inr 0) = -1 ∨ F (.inl 0) (.inr 0) = 3) : False := by
  let S := F - Xᵀ * (model 6 L)⁻¹ * X
  let E := S.submatrix Sum.inl Sum.inr
  have pd : S.PosDef := (schur_pd c.pd X F).mp p.pd
  have entry (i j) : S i j = F i j - form L (X.col i) (X.col j) := by
    unfold S
    rw [Matrix.mul_assoc]
    rfl
  have diag (i) : F i i = 27 := p.diag (.inr i)
  have cornerEq (g : Fin 2 → FourPts) (edge : F (g 0) (g 1) = -5) :
      S.submatrix g g = side L (X.col (g 0)) (X.col (g 1)) := by
    ext i j
    rw [submatrix_apply]
    fin_cases i <;> fin_cases j
    · rw [entry,diag]
      rfl
    · rw [entry]
      exact congrArg (· - form L (X.col (g 0)) (X.col (g 1))) edge
    · rw [mirror pd,entry]
      exact congrArg (· - form L (X.col (g 0)) (X.col (g 1))) edge
    · rw [entry,diag]
      rfl
  have eq : S = fromBlocks
      (side L (X.col (.inl 0)) (X.col (.inl 1))) E Eᵀ
      (side L (X.col (.inr 0)) (X.col (.inr 1))) := by
    rw [← cornerEq Sum.inl left,← cornerEq Sum.inr right]
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact mirror pd _ _
    · rfl
  have big : 256*(floor:ℚ) ≤ (d (P L) (M L):ℚ)*S.det := by
    have ge := p.raw
    rw [schur_det c.pd] at ge
    change (4:ℚ)^26*R^2 ≤ (model 6 L).det*S.det at ge
    have d' := c.det
    rw [congrArg (fun n : ℕ => (4:ℚ)^n) size] at d'
    norm_num [R,floor] at ge ⊢
    linarith only [ge,congrArg (· * S.det) d']
  rw [eq] at pd big
  exact joint_impossible c size (ordinary _) (ordinary _) (ordinary _) (ordinary _)
    cross (entry _ _) pd big

end Order27.Forced
