import Exact.Basics
import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Exact
open Matrix
variable {n : ℕ}

theorem gram_pd (X : Sq n) (h : X.det ≠ 0) : (gram X).PosDef := by
  have p : Xᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have q := Matrix.PosDef.conjTranspose_mul_self Xᵀ (mulVec_injective_of_det_ne_zero p)
  simpa [gram, Matrix.conjTranspose_eq_transpose_of_trivial] using q

/-- All dimensions and congruences here are for the unscaled, ordinary determinant. -/
structure Candidate (G : Sq n) (d : ℕ) : Prop where
  pd : G.PosDef
  sym : Gᵀ = G
  diag : ∀ i, G i i = n
  strict : ∀ i j, i ≠ j → -(n:ℤ) < G i j ∧ G i j < n
  residue : ∀ i j, 4 ∣ G i j - n
  square : G.det = (d : ℤ)^2
  integral : ∃ A : Sq n, G = gram A

theorem candidate {X : Sq n} (s : Signs X) (h : Normal X) (p : X.det ≠ 0) :
    Candidate (gram X) X.det.natAbs := by
  refine ⟨gram_pd X p, ?_, gram_diag s, fun _ _ => gram_strict s p, gram_mod s h, ?_, ⟨X,rfl⟩⟩
  · simp [gram, transpose_mul]
  · rw [gram_det, Int.natCast_natAbs, sq_abs]

theorem column_eq (X A : Sq n) (j : Fin n) :
    (Xᵀ * (A * X)) j j = ∑ i, X i j * ∑ k, A i k * X k j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

def form (A : Sq n) (v : Fin n → ℤ) := ∑ i, v i * ∑ k, A i k * v k

theorem actual_adj (X : Sq n) :
    (gram X).adjugate * X = X.det • Xᵀ.adjugate := by
  rw [gram, adjugate_mul_distrib, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]

theorem actual_norm (X : Sq n) :
    Xᵀ * ((gram X).adjugate * X) = (gram X).det • (1 : Sq n) := by
  rw [actual_adj, Matrix.mul_smul, Matrix.mul_adjugate, det_transpose, smul_smul, gram_det, sq]

theorem actual_congruence {X : Sq (n+1)} (s : Signs X) (j i : Fin (n+1)) :
    ((X.det.natAbs : ℤ) * 2^(n-1)) ∣
      ∑ k, (gram X).adjugate i k * X k j := by
  rw [← Matrix.mul_apply, actual_adj, Matrix.smul_apply, smul_eq_mul, Int.natCast_natAbs]
  exact mul_dvd_mul (by simp) (sign_adj (trans_sign s) i j)

theorem move (X : Sq n) (t : ℕ) :
    gram X ^ t * X = X * gram Xᵀ ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, pow_succ']
    simp only [gram, transpose_transpose, Matrix.mul_assoc]

theorem opposite (X : Sq n) (t : ℕ) :
    gram Xᵀ ^ (t+1) = Xᵀ * (gram X ^ t * X) := by
  rw [move, pow_succ', ← Matrix.mul_assoc]
  simp [gram]

theorem same_trace (X : Sq n) (t : ℕ) :
    (gram Xᵀ ^ (t+1)).trace = (gram X ^ (t+1)).trace := by
  rw [opposite, Matrix.trace_mul_comm, Matrix.mul_assoc, pow_succ]
  rfl

/-- The same vector must work for the inverse form, the cofactor
congruences and every moment. We use the unscaled adjugate throughout. -/
def Column (G H : Sq n) (d : ℕ) (j : Fin n) (v : Fin n → ℤ) : Prop :=
  (∀ i, PM (v i)) ∧ form G.adjugate v = G.det ∧
  (∀ i, (d:ℤ) * 2^(n-2) ∣ ∑ k, G.adjugate i k * v k) ∧
  (∀ t : ℕ, form (G^t) v = (H^(t+1)) j j)
def Match (G H : Sq n) (d : ℕ) : Prop :=
  (∀ t : ℕ, (H^(t+1)).trace = (G^(t+1)).trace) ∧
  ∀ j, ∃ v, Column G H d j v

theorem match_actual {X : Sq (n+1)} (s : Signs X) :
    Match (gram X) (gram Xᵀ) X.det.natAbs := by
  refine ⟨same_trace X, fun j => ⟨fun i => X i j, fun i => s i j, ?_, actual_congruence s j, ?_⟩⟩
  · unfold form
    rw [← column_eq, actual_norm]
    simp
  · intro t
    exact (column_eq X _ j).symm.trans (congrArg (fun M : Sq (n+1) => M j j) (opposite X t).symm)

/-- If both normalized Gram matrices must occur in a family and every
pair in that family fails the column test, a strict improvement is impossible. -/
def Covers (n r : ℕ) (F : ℕ → Sq n → Prop) :=
  ∀ k, r < k → ∀ G, Candidate G (2^(n-1)*k) → F k G
def Separates (n r : ℕ) (F : ℕ → Sq n → Prop) :=
  ∀ k, r < k → ∀ G H, F k G → F k H → ¬Match G H (2^(n-1)*k)

theorem via_pairs (r : ℕ) (hn : Odd (n+1)) (F : ℕ → Sq (n+1) → Prop)
    (full : Covers (n+1) r F) (empty : Separates (n+1) r F) :
    Upper (n+1) (2^n*r) := by
  intro X s
  by_contra! big
  obtain ⟨Y,hY,de,normal⟩ := normalise hn X s
  rw [← de] at big
  obtain ⟨k,better,eq⟩ := step_above hY r big
  have p : Y.det ≠ 0 := by intro e; rw [e] at big; omega
  have p' : Yᵀ.det ≠ 0 := by rwa [det_transpose]
  have left := candidate hY normal p
  have right := candidate (trans_sign hY) (trans_normal normal) p'
  have found := match_actual hY
  rw [eq] at left found
  rw [det_transpose, eq] at right
  exact empty k better _ _ (full k better _ left) (full k better _ right) found
end Exact

namespace Exact
open Matrix
variable {n : ℕ}

theorem lift_column {X : Sq n} (nz : X.det ≠ 0) (p : ℤ) (u : Fin n → ℤ)
    (hu : ∀ i, (X.det.natAbs : ℤ)*p ∣ (gram X *ᵥ u) i) (j) :
    p ∣ (Xᵀ *ᵥ u) j := by
  have h : X.det * p ∣ (X.adjugate *ᵥ (gram X *ᵥ u)) j := by
    unfold mulVec dotProduct
    apply Finset.dvd_sum
    intro k _
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (hu k)
    rw [Int.natCast_natAbs]
    exact mul_dvd_mul (by simp) (dvd_refl _)
  rw [gram, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ X.adjugate X,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul] at h
  exact (mul_dvd_mul_iff_left nz).mp h

theorem odd_projection {X : Sq n} (s : Signs X) (w : Fin n → ℤ)
    (odd : ¬ (2:ℤ) ∣ ∑ i, w i) (j) : (Xᵀ *ᵥ w) j ≠ 0 := by
  intro bad
  have h : (2:ℤ) ∣ (∑ i, w i) - (Xᵀ *ᵥ w) j := by
    unfold mulVec dotProduct
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    change (2:ℤ) ∣ w i - X i j * w i
    rcases s i j with e|e <;> rw [e] <;> omega
  rw [bad,sub_zero] at h
  exact odd h

theorem move_projection {X : Sq n} (p : ℤ) (u w : Fin n → ℤ)
    (h : ∀ i, p ∣ u i - w i) (j) :
    p ∣ (Xᵀ *ᵥ u) j - (Xᵀ *ᵥ w) j := by
  change p ∣ (Xᵀ *ᵥ u - Xᵀ *ᵥ w) j
  rw [← Matrix.mulVec_sub]
  unfold mulVec dotProduct
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (h i) _)

/-- A short odd vector in a congruence class of the lifted dual lattice
excludes an entire Gram matrix without enumerating its sign columns. -/
theorem odd_bound {X : Sq n} (s : Signs X) (nz : X.det ≠ 0)
    (p : ℤ) (u w : Fin n → ℤ)
    (hu : ∀ i, (X.det.natAbs : ℤ)*p ∣ (gram X *ᵥ u) i)
    (hw : ∀ i, p ∣ u i - w i) (odd : ¬ (2:ℤ) ∣ ∑ i, w i) :
    (n : ℤ) * p^2 ≤ form (gram X) w := by
  have each (j) : p^2 ≤ (Xᵀ *ᵥ w) j * (Xᵀ *ᵥ w) j := by
    have a := lift_column nz p u hu j
    have b := move_projection (X:=X) p u w hw j
    have d : p ∣ (Xᵀ *ᵥ w) j := by simpa using dvd_sub a b
    have h := odd_projection s w odd j
    have h' : 0 < (Xᵀ *ᵥ w) j * (Xᵀ *ᵥ w) j := mul_self_pos.mpr h
    rw [sq]
    exact Int.le_of_dvd h' (mul_dvd_mul d d)
  change (n:ℤ)*p^2 ≤ w ⬝ᵥ ((X * Xᵀ) *ᵥ w)
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  simpa [dotProduct] using h

def Safe (G : Sq n) (d : ℕ) : Prop :=
  ∀ (p : ℤ) (u w : Fin n → ℤ),
    (∀ i, (d:ℤ)*p ∣ (G *ᵥ u) i) → (∀ i, p ∣ u i - w i) →
    (¬ (2:ℤ) ∣ ∑ i, w i) → (n:ℤ)*p^2 ≤ form G w

theorem actual_safe {X : Sq n} (s : Signs X) (nz : X.det ≠ 0) :
    Safe (gram X) X.det.natAbs := odd_bound s nz

end Exact
