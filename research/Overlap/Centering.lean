import Overlap.Projection

/-!
# Exact projections onto vectors supported on a prescribed set

The mask retains the selected entries. Subtracting the averaging
operator gives the orthogonal projection onto their sum-zero space.
-/
namespace Overlap
open Exact Matrix
variable {n : ℕ}

def mask (F : SetN n) : Q n :=
  diagonal (fun i => if i ∈ F then 1 else 0)

def average (F : SetN n) : Q n :=
  Matrix.of (fun i j => if i ∈ F ∧ j ∈ F then (F.card:ℚ)⁻¹ else 0)

def center (F : SetN n) := mask F - average F

theorem mask_mul (F : SetN n) (A : Q n) (i j : Fin n) :
    (mask F * A) i j = if i ∈ F then A i j else 0 := by
  by_cases h : i ∈ F <;> simp [mask,Matrix.diagonal_mul,h]

theorem mul_mask (F : SetN n) (A : Q n) (i j : Fin n) :
    (A * mask F) i j = if j ∈ F then A i j else 0 := by
  by_cases h : j ∈ F <;> simp [mask,Matrix.mul_diagonal,h]

theorem average_mul (F : SetN n) (A : Q n) (i j : Fin n) :
    (average F * A) i j =
      if i ∈ F then (F.card:ℚ)⁻¹ * ∑ k ∈ F, A k j else 0 := by
  by_cases h : i ∈ F
  · simp [average,Matrix.mul_apply,h,ite_mul,Finset.mul_sum]
  simp [average,Matrix.mul_apply,h]

theorem centered {F : SetN n} {A : Q n}
    (eq : ∀ i ∈ F, ∀ k ∈ F, ∀ j, A i j = A k j) :
    center F * A = 0 := by
  ext i j
  rw [center,Matrix.sub_mul,Matrix.sub_apply,mask_mul,average_mul]
  by_cases h : i ∈ F
  · have ne : (F.card:ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨i,h⟩).ne'
    rw [ite_eq_left h,ite_eq_left h,
      Finset.sum_congr rfl (fun k hk => eq k hk i h j),Finset.sum_const,nsmul_eq_mul,
      inv_mul_cancel_left₀ ne,sub_self,Matrix.zero_apply]
  simp [h]

theorem mask_proj (F : SetN n) : Projection (mask F) := by
  constructor
  · simp [mask]
  ext i j
  rw [mask_mul]
  by_cases hi : i ∈ F <;> simp [mask,Matrix.diagonal_apply,hi]

theorem center_proj (F : SetN n) : Projection (center F) := by
  have avg : (average F)ᵀ = average F := by
    ext i j
    simp [average,and_comm]
  have ma : mask F * average F = average F := by
    ext i j
    rw [mask_mul]
    by_cases hi : i ∈ F <;> simp [average,hi]
  have z : center F * average F = 0 := by
    apply centered
    intro i hi k hk j
    simp [average,hi,hk]
  have am : average F * mask F = average F := by
    simpa only [transpose_mul,avg,(mask_proj F).symm] using congrArg Matrix.transpose ma
  refine ⟨by rw [center,transpose_sub,avg,(mask_proj F).symm],?_⟩
  calc
    _ = center F * mask F - center F * average F := Matrix.mul_sub _ _ _
    _ = center F := by rw [z,sub_zero,center,Matrix.sub_mul,(mask_proj F).sq,am]

theorem average_proj (F : SetN n) : Projection (mask F - center F) := by
  rw [center,sub_sub_cancel]
  constructor
  · ext i j
    simp [average,and_comm]
  have z : center F * average F = 0 := by
    apply centered
    intro i hi k hk j
    simp [average,hi,hk]
  rw [center,Matrix.sub_mul,sub_eq_zero] at z
  rw [← z]
  ext i j
  rw [mask_mul]
  by_cases hi : i ∈ F <;> simp [average,hi]

theorem trace_center {F : SetN n} (ne : F.Nonempty) :
    (center F).trace = (F.card:ℚ) - 1 := by
  have nz : (F.card:ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ne).ne'
  rw [center,Matrix.trace_sub]
  simp [mask,average,Matrix.trace,nz]

theorem mask_energy (F T : SetN n) {X : Q n} (sign : ∀ i j, X i j * X i j = 1) :
    Projection.energy (mask F) X (mask T) = (F.card:ℚ) * T.card := by
  unfold Projection.energy
  rw [Matrix.trace]
  have term (i : Fin n) : (mask F * X * mask T * Xᵀ).diag i =
      if i ∈ F then (T.card:ℚ) else (0:ℚ) := by
    rw [Matrix.diag_apply,Matrix.mul_apply]
    by_cases h : i ∈ F <;>
      simp [mul_mask,mask_mul,h,ite_mul,sign]
  rw [Finset.sum_congr rfl (fun i _ => term i)]
  simp

theorem center_energy (F T : SetN n) {X : Q n} (sign : ∀ i j, X i j * X i j = 1) :
    Projection.energy (center F) X (center T) ≤ (F.card:ℚ) * T.card := by
  rw [← mask_energy F T sign]
  exact (mask_proj F).mono (center_proj T) (average_proj F) (average_proj T) X

end Overlap
