import Global29.Complement
import Global29.MatchRules
import Mathlib.RingTheory.Int.Basic

/-!
# Orthogonal coordinates for the matching

For each pair of rows x and y with scalar product −3, use the integral
coordinates (x+y)/2 and (x−y)/2. The latter twelve rows are orthogonal
with squared norm 16. The fifteen remaining rows have Gram matrix
diag(12, …, 12, 28, 28, 28) + J. This gives an explicit scaled dual.
-/
namespace Global29.Matching
open Matrix Global29.Complement

abbrev Index := Fin 29
abbrev Row := Fin 12 ⊕ Fin 3 ⊕ Fin 12
abbrev Array29 := Matrix Row Index ℤ

def u (i : Fin 12) : Row := .inl i
def s (i : Fin 3) : Row := .inr (.inl i)
def v (i : Fin 12) : Row := .inr (.inr i)

def d : Row → ℤ := Sum.elim (fun _ => 12) (Sum.elim (fun _ => 28) (fun _ => 16))
def e : Row → ℤ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => 0))

def model : Matrix Row Row ℤ := diagonal d + vecMulVec e e

theorem model_det : model.det = 59*(12^6*16^6*28)^2 := by
  let A := model.map (Int.castRingHom ℚ)
  let b : Row → ℚ := fun i => e i
  let a : Row → ℚ := fun i => (e i : ℚ) / d i
  have eq : A = diagonal (fun i => (d i:ℚ)) *
    (1 + replicateCol Unit a * replicateRow Unit b) := by
    ext i j
    rw [diagonal_mul]
    change (model i j:ℚ) = _
    have dn : (d i:ℚ) ≠ 0 := by
      rcases i with i|i|i <;> norm_num [d]
    by_cases h : i=j
    · subst j
      simp [model,vecMulVec_apply,Matrix.mul_apply,a,b]
      field_simp
    simp [model,vecMulVec_apply,Matrix.mul_apply,a,b,h]
    field_simp
  have cast : (model.det : ℚ) = A.det := (Int.castRingHom ℚ).map_det _
  rw [eq,det_mul,det_diagonal,det_one_add_replicateCol_mul_replicateRow] at cast
  apply Int.cast_injective (α:=ℚ)
  rw [cast]
  norm_num [dotProduct,Fintype.prod_sum_type,Fintype.sum_sum_type,a,b,d,e]

def uv (Y : Array29) (j k : Index) := ∑ i, Y (u i) j * Y (u i) k
def sv (Y : Array29) (j k : Index) := ∑ i, Y (s i) j * Y (s i) k
def vv (Y : Array29) (j k : Index) := ∑ i, Y (v i) j * Y (v i) k

def point (Y : Array29) (j : Index) : Point :=
  ⟨uv Y j j,∑ i, Y (u i) j,∑ i, Y (s i) j⟩

def height (Y : Array29) (j : Index) := (point Y j).scale

def dual (Y : Array29) : Array29 :=
  Matrix.of (Sum.elim (fun i j => 4956*Y (u i) j - 28*height Y j)
    (Sum.elim (fun i j => 2124*Y (s i) j - 12*height Y j)
      (fun i j => 3717*Y (v i) j)))

def block (Y : Array29) := residual Y (dual Y) 59472

variable {Y : Array29}

private theorem plain (Y : Array29) (j : Index) :
    (∑ i, e i * dual Y i j) = 336 * height Y j := by
  simp only [e,dual,Matrix.of_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,one_mul,
    zero_mul,Finset.sum_const_zero,add_zero,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [height,point,Point.scale]
  norm_num
  ring

theorem solve (g : Y*Yᵀ=model) : (Y*Yᵀ)*dual Y = (59472:ℤ) • Y := by
  rw [g,model,Matrix.add_mul]
  ext i j
  have proj : (vecMulVec e e * dual Y) i j = e i * (336*height Y j) := by
    rw [← plain,Matrix.mul_apply,Finset.mul_sum]
    simp only [vecMulVec_apply,mul_assoc]
  rw [Matrix.add_apply,diagonal_mul,proj,Matrix.smul_apply,smul_eq_mul]
  rcases i with i|i|i <;> simp [e,d,dual,u,s,v] <;> ring

theorem expansion (Y : Array29) (j k : Index) :
    block Y j k =
      (if j=k then 59472 else 0) + 4*height Y j*height Y k -
        4956*uv Y j k - 3717*vv Y j k - 2124*sv Y j k := by
  have eq : ((59472:ℤ) • (1 : Matrix Index Index ℤ)) j k = (if j=k then 59472 else 0) := by
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split <;> simp
  rw [block,residual,Matrix.sub_apply,eq,Matrix.mul_apply,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply,dual,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    uv,vv,sv,u,s,v]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  simp only [mul_left_comm (Y _ _) _ (Y _ _),← Finset.mul_sum,
    mul_left_comm (Y _ _) _ (height Y _),← Finset.sum_mul]
  simp only [height,point,Point.scale,u,s]
  ring

theorem integral_area (g : Y*Yᵀ=model) (j k : Index) :
    ∃ a : ℤ, block Y j j * block Y k k - (block Y j k)^2 = 59*a^2 := by
  exact area (solve g) (by simp [Row,Index]) (by decide) (g ▸ model_det : (Y*Yᵀ).det = 59*(12^6*16^6*28)^2)
    (by decide) (by decide) _ _

#print axioms integral_area
end Global29.Matching
