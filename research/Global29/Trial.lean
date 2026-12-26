import Global29.Projection
import Closure.Border

/-!
# A Schur bound from any integer trial vector

Taking unrestricted rational maxima is unnecessary. Any integer
numerator z and nonzero denominator a give a valid inequality.
The homogeneous statement even allows a=0.
-/

namespace Global29
open Matrix Exact

abbrev ZVec := I → ℤ

theorem shadow {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℚ} (ps : B.PosSemidef)
    (nz : IsUnit B.det) (v z : ι → ℚ) (a : ℚ) :
    2*a*(z ⬝ᵥ v) - z ⬝ᵥ B *ᵥ z ≤ a^2 * ((v ᵥ* B⁻¹) ⬝ᵥ v) := by
  let w := B⁻¹ *ᵥ v
  have cancel : B *ᵥ w = v := by
    rw [show w = B⁻¹ *ᵥ v from rfl,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv B nz,Matrix.one_mulVec]
  have sym : Bᵀ = B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using ps.isHermitian.eq
  have extra : w ᵥ* B = v := by rw [← Matrix.mulVec_transpose,sym,cancel]
  have inver : v ᵥ* B⁻¹ = w := by
    rw [← Matrix.mulVec_transpose,Matrix.transpose_nonsing_inv,sym]
  have p := ps.dotProduct_mulVec_nonneg (z-a • w)
  rw [star_trivial,Matrix.mulVec_sub,Matrix.mulVec_smul,cancel,
    sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,Matrix.dotProduct_mulVec w,extra,dotProduct_comm v,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at p
  rw [inver]
  linarith only [p]

def lin (G : Sq 29) (R : FSet) (j : I) (z : ZVec) := ∑ i ∈ R, z i * G j i

def form (G : Sq 29) (R : FSet) (z : ZVec) := ∑ i ∈ R, ∑ k ∈ R, z i * G i k * z k

variable {X : Sq 29} {R F M : FSet} {j : I} {d : ℕ}

theorem trial (c : Candidate (gram X) d) (miss : j ∉ R) (z : ZVec) (a : ℤ) :
    (2*a*lin (gram X) R j z - form (gram X) R z)*vol (gram X) R ≤
      a^2*(29*vol (gram X) R-vol (gram X) (insert j R)) := by
  let G := gram X
  let B := (rat G).submatrix (ix (s:=R)) (ix (s:=R))
  let v := fun i : R => rat G j i
  let w := fun i : R => (z i:ℚ)
  have hp := vol_pos c.pd R
  have nz : IsUnit B.det := by
    have da : B.det = (vol G R : ℚ) := (cast_minor _ _ _).symm
    rw [da,isUnit_iff_ne_zero]
    exact_mod_cast hp.ne'
  have ps : B.PosSemidef := by
    have p := Matrix.posSemidef_self_mul_conjTranspose (rat X)
    rw [conjTranspose_eq_transpose_of_trivial] at p
    unfold B G gram rat
    rw [Matrix.map_mul]
    exact p.submatrix _
  have e := shadow ps nz v w a
  have z1 : w ⬝ᵥ v = (lin G R j z : ℚ) := by
    rw [lin,← Finset.sum_coe_sort R,Int.cast_sum]
    simp only [dotProduct,Int.cast_mul]
    rfl
  have z2 : w ⬝ᵥ B *ᵥ w = (form G R z : ℚ) := by
    unfold form
    rw [← Finset.sum_coe_sort R,Int.cast_sum]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_coe_sort R,Int.cast_sum,Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Int.cast_mul,Int.cast_mul,← mul_assoc]
    rfl
  rw [z1,z2] at e
  have r := one_border G R hp j j
  rw [single_eq _ _ miss] at r
  have vs (i : R) : rat G i j = v i := congrArg (Int.cast : ℤ → ℚ) (Flat.sym c j i)
  have vv : rat G j j = 29 := by
    change (gram X j j:ℚ) = _
    rw [c.diag];norm_num
  simp only [residual,vs,vv] at r
  change (vol G (insert j R):ℚ) = (vol G R:ℚ)*(29-(v ᵥ* B⁻¹) ⬝ᵥ v) at r
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  change (2*(a:ℚ)*↑(lin G R j z)-↑(form G R z))*↑(vol G R) ≤
    (a:ℚ)^2*(29*↑(vol G R)-↑(vol G (insert j R)))
  rw [r]
  linarith only [mul_le_mul_of_nonneg_right e
    (show (0:ℚ) ≤ vol G R by exact_mod_cast hp.le)]

theorem form_union {G : Sq 29} (sym : Gᵀ = G) (sub : F ⊆ R) (rem : M = R \ F)
    (flat : ∀ i ∈ F, ∀ k ∈ M, G i k = 1) (z : ZVec) :
    form G R z = form G F z + 2*(∑ i ∈ F, z i)*(∑ k ∈ M, z k) + form G M z := by
  have split (g : I → ℤ) : ∑ i ∈ R, g i = (∑ i ∈ F,g i) + ∑ i ∈ M,g i := by
    rw [rem,add_comm,Finset.sum_sdiff sub]
  have c₁ (i : I) (hi : i ∈ F) :
      ∑ k ∈ M,z i*G i k*z k = z i*(∑ k ∈ M,z k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [flat i hi k hk,mul_one]
  have c₂ (i : I) (hi : i ∈ M) :
      ∑ k ∈ F,z i*G i k*z k = z i*(∑ k ∈ F,z k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by
      rw [show G i k = G k i from congrArg (fun A : Sq 29 => A k i) sym,flat k hk i hi,mul_one]
  unfold form
  conv_lhs => rw [split]
  have k (i : I) := split (fun k => z i * G i k * z k)
  conv_lhs =>
    simp only [k,Finset.sum_add_distrib,Finset.sum_congr rfl c₁,Finset.sum_congr rfl c₂,
      ← Finset.sum_mul]
  ring

theorem form_flat {G : Sq 29} (c : Candidate G d) (pl : Flat.Plain G F 1)
    (z : ZVec) : form G F z = 28*(∑ i ∈ F,z i^2)+(∑ i ∈ F,z i)^2 := by
  have cell (i : I) (hi : i ∈ F) (k : I) (hk : k ∈ F) :
      z i * G i k * z k = (if i=k then 28*z i^2 else 0) + z i*z k := by
    by_cases e : i=k
    · subst k; rw [c.diag,ite_eq_left rfl];norm_num;ring
    rw [pl _ hi _ hk e,ite_eq_right e,mul_one,zero_add]
  have line (i : I) (hi : i ∈ F) :
      ∑ k ∈ F,z i * G i k * z k = 28*z i^2+z i*(∑ k ∈ F,z k) := by
    rw [Finset.sum_congr rfl (cell i hi),Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left hi,
      Finset.mul_sum F z]
  rw [form,Finset.sum_congr rfl line,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,sq]

#check trial
#print axioms trial
end Global29
