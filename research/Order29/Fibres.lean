import Exact.Pair

/-!
# Twin columns and the shifted Gram kernel

If columns of the opposite Gram agree after subtracting a scalar diagonal,
half the difference of two corresponding sign columns is a bounded integral
kernel vector for the same shift of the first Gram.  All the columns in the
class have to coexist in one matrix.  In particular their common coordinates
consume a fixed part of the squared norm of their sum.

All statements use ordinary, unscaled Grams.  They do not assume a candidate
enumeration, an inverse, or a determinant bound.
-/
namespace Exact.Fibre
open Matrix
variable {n : ℕ}
abbrev Idx (n : ℕ) := Fin n
abbrev SetI (n : ℕ) := Finset (Idx n)

def shift (G : Sq n) (d : ℤ) : Sq n :=
  Matrix.of fun i j => G i j - if i = j then d else 0

/-- Equal columns in the shifted opposite Gram, on a specified subset. -/
def Class (H : Sq n) (d : ℤ) (T : SetI n) : Prop :=
  ∀ j ∈ T, ∀ k ∈ T, ∀ l, shift H d l j = shift H d l k

/-- The integral unit cube in a kernel. -/
def SmallZero (M : Sq n) (v : Idx n → ℤ) : Prop :=
  (∀ i, -1 ≤ v i ∧ v i ≤ 1) ∧ ∀ l, ∑ i, M l i * v i = 0

def Forced (M : Sq n) (i : Idx n) : Prop :=
  ∀ v, SmallZero M v → v i = 0

def Linked (M : Sq n) (i u : Idx n) : Prop :=
  ∀ v, SmallZero M v → (v i = 0 ↔ v u = 0)

def total (X : Sq n) (T : SetI n) (i : Idx n) := ∑ j ∈ T, X i j

variable {X G H M : Sq n} {T F : SetI n} {d : ℤ} {i u j k : Idx n}

theorem shift_intertwine (X : Sq n) (d : ℤ) :
    shift (gram X) d * X = X * shift (gram Xᵀ) d := by
  have eq (A : Sq n) : shift A d = A - d • (1 : Sq n) := by
    ext a b
    simp only [shift,of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul, Matrix.one_apply, mul_ite,mul_one,mul_zero]
  rw [eq,eq,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  simp only [gram, transpose_transpose, Matrix.mul_assoc]

theorem Class.off (h : Class (gram Xᵀ) d T) (s : Signs X)
    (hj : j ∈ T) (hk : k ∈ T) :
    gram Xᵀ j k = (if j = k then d else 0) + n - d := by
  have e := h j hj k hk j
  simp only [shift, of_apply, gram_diag (trans_sign s), ↓reduceIte] at e
  omega

theorem Class.same (h : Class (gram Xᵀ) d T)
    (hj : j ∈ T) (hk : k ∈ T) (a : Idx n) :
    (shift (gram X) d * X) a j = (shift (gram X) d * X) a k := by
  rw [shift_intertwine, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [h j hj k hk l]

def half (X : Sq n) (j k : Idx n) (a : Idx n) := (X a j - X a k) / 2

theorem half_eq (s : Signs X) (a j k : Idx n) :
    2 * half X j k a = X a j - X a k := by
  unfold half
  rcases s a j with e|e <;> rcases s a k with f|f <;> rw [e,f] <;> decide

theorem half_zero (s : Signs X) (a j k : Idx n) :
    half X j k a = 0 ↔ X a j = X a k := by
  have := half_eq s a j k
  omega

theorem Class.small (h : Class (gram Xᵀ) d T) (s : Signs X)
    (hj : j ∈ T) (hk : k ∈ T) : SmallZero (shift (gram X) d) (half X j k) := by
  constructor
  · intro a
    have := half_eq s a j k
    rcases s a j with e|e <;> rcases s a k with f|f <;> omega
  intro l
  have e : 2 * (∑ a, shift (gram X) d l a * half X j k a) =
      (shift (gram X) d * X) l j - (shift (gram X) d * X) l k := by
    rw [Finset.mul_sum, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm,half_eq s, mul_sub]
  rw [h.same hj hk l, sub_self] at e
  omega

theorem Class.fixed (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : Forced (shift (gram X) d) i) (hj : j ∈ T) (hk : k ∈ T) :
    X i j = X i k :=
  (half_zero s _ _ _).mp (f _ (h.small s hj hk))

theorem Forced.link (fi : Forced M i) (fu : Forced M u) : Linked M i u :=
  fun v h => ⟨fun _ => fu v h, fun _ => fi v h⟩

theorem Class.link (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : Linked (shift (gram X) d) i u) (hj : j ∈ T) (hk : k ∈ T) :
    X i j * X u j = X i k * X u k := by
  have e := f _ (h.small s hj hk)
  rw [half_zero s, half_zero s] at e
  rcases s i j with a|a <;> rcases s u j with b|b <;>
    rcases s i k with c|c <;> rcases s u k with g|g <;>
    rw [a,b,c,g] at e <;> rw [a,b,c,g] <;> norm_num at e <;> decide

theorem Class.mass (h : Class (gram Xᵀ) d T) (s : Signs X) :
    ∑ i, total X T i ^ 2 = d * T.card + ((n:ℤ)-d) * (T.card:ℤ)^2 := by
  have e (i : Idx n) : total X T i ^ 2 = ∑ j ∈ T, ∑ k ∈ T, X i j * X i k := by
    rw [total, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [e]
  rw [Finset.sum_comm]
  have inner (j) (hj : j ∈ T) :
      (∑ i, ∑ k ∈ T, X i j * X i k) = d + (T.card:ℤ)*((n:ℤ)-d) := by
    rw [Finset.sum_comm]
    have pair (k) (hk : k ∈ T) :
        (∑ i, X i j * X i k) = (if j=k then d else 0) + ((n:ℤ)-d) := by
      rw [← add_sub_assoc]
      exact h.off s hj hk
    rw [Finset.sum_congr rfl pair]
    simp [Finset.sum_add_distrib,hj,mul_sub]
  rw [Finset.sum_congr rfl inner,Finset.sum_const,nsmul_eq_mul]
  ring

theorem Class.cost (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : Forced (shift (gram X) d) i) : total X T i ^ 2 = (T.card:ℤ)^2 := by
  by_cases ne : T.Nonempty
  · obtain ⟨j,hj⟩ := ne
    rw [total,Finset.sum_congr rfl (fun k hk => h.fixed s f hk hj),
      Finset.sum_const,nsmul_eq_mul,mul_pow]
    rcases s i j with e|e <;> rw [e] <;> ring
  · simp [total,Finset.not_nonempty_iff_eq_empty.mp ne]

/-- The energy spent on forced coordinates is bounded by the total.
No condition is placed on the remaining rows. -/
theorem Class.budget (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : ∀ i ∈ F, Forced (shift (gram X) d) i) :
    (F.card:ℤ) * (T.card:ℤ)^2 ≤ d * T.card + ((n:ℤ)-d) * (T.card:ℤ)^2 := by
  have e := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => total X T i ^ 2)
    (Finset.subset_univ F) (fun i _ _ => sq_nonneg _)
  rw [h.mass s, Finset.sum_congr rfl (fun i hi => h.cost s (f i hi)),
    Finset.sum_const,nsmul_eq_mul] at e
  exact e

theorem Class.capacity (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : ∀ i ∈ F, Forced (shift (gram X) d) i) (hd : 0 ≤ d) :
    ((F.card:ℤ) - ((n:ℤ)-d)) * T.card ≤ d := by
  by_cases ht : (T.card:ℤ) = 0
  · rw [ht,mul_zero]; exact hd
  apply le_of_mul_le_mul_right _ (show 0 < (T.card:ℤ) by omega)
  linarith [h.budget s f]

theorem Class.agreement (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : Linked (shift (gram X) d) i u) :
    2 * (T.card:ℤ) ≤ n + |gram X i u| := by
  by_cases ne : T.Nonempty
  · obtain ⟨j,hj⟩ := ne
    let a := X i j * X u j
    have pa : PM a := pm_mul (s i j) (s u j)
    let v := fun k => a * (X i k * X u k) + 1
    have pos (k) : 0 ≤ v k := by
      rcases pm_mul pa (pm_mul (s i k) (s u k)) with e|e <;>
        simp only [v,e] <;> decide
    have val (k) (hk : k ∈ T) : v k = 2 := by
      unfold v
      rw [h.link s f hk hj]
      change a*a+1=2
      rw [pm_sq pa]
      decide
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=v)
      (Finset.subset_univ T) (fun k _ _ => pos k)
    rw [Finset.sum_congr rfl val, Finset.sum_const,nsmul_eq_mul] at bound
    have eq : ∑ k, v k = a * gram X i u + n := by
      simp [v,gram,Matrix.mul_apply,Finset.sum_add_distrib,Finset.mul_sum]
    rw [eq] at bound
    have small : a * gram X i u ≤ |gram X i u| := by
      rcases pa with e|e
      · simpa [e] using le_abs_self (gram X i u)
      · simpa [e] using neg_le_abs (gram X i u)
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
    positivity

end Exact.Fibre
