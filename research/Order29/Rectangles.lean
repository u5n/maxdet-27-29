import Order29.Certificates

/-!
# A rectangle bound from linked coordinates

Rows in F are linked in the small kernel of G − dI. Columns in T are
twins in the shifted opposite Gram. All 2-by-2 sign products on the
rectangle F × T equal one. Each column indexed by T therefore consumes
|F|² units of the squared norm of an explicitly signed sum of rows.
-/
namespace Exact.Fibre
open Matrix
variable {n : ℕ} {X M : Sq n} {T F : SetI n} {d : ℤ} {i u j k : Idx n}

def Rect (M : Sq n) (F : SetI n) :=
  ∀ i ∈ F, ∀ u ∈ F, Linked M i u

def cross (X : Sq n) (F : SetI n) (j k : Idx n) : ℤ := ∑ i ∈ F, X i j * X i k

def boxSum (G : Sq n) (F : SetI n) : ℤ := ∑ i ∈ F, ∑ u ∈ F, |G i u|

theorem cross_sq (X : Sq n) (F : SetI n) (j k : Idx n) :
    cross X F j k ^ 2 = ∑ i ∈ F, ∑ u ∈ F, (X i j*X u j) * (X i k*X u k) := by
  rw [cross,sq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem Class.rectangle (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : Rect (shift (gram X) d) F) (hj : j ∈ T) (hk : k ∈ T) :
    cross X F j k ^ 2 = (F.card:ℤ)^2 := by
  rw [cross_sq]
  have e (i) (hi : i ∈ F) (u) (hu : u ∈ F) :
      (X i j*X u j) * (X i k*X u k) = 1 := by
    rw [h.link s (f i hi u hu) hk hj]
    exact pm_sq (pm_mul (s i j) (s u j))
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (e i hi))]
  simp [sq]

theorem cross_norm (X : Sq n) (F : SetI n) (j : Idx n) :
    (∑ k, cross X F j k ^ 2) = ∑ i ∈ F, ∑ u ∈ F, (X i j*X u j) * gram X i u := by
  simp only [cross_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum,gram_entry]

theorem Class.signed_budget (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : Rect (shift (gram X) d) F) (hj : j ∈ T) :
    (T.card:ℤ) * (F.card:ℤ)^2 ≤ ∑ i ∈ F, ∑ u ∈ F, (X i j * X u j) * gram X i u := by
  have e := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => cross X F j k ^ 2)
    (Finset.subset_univ T) (fun _ _ _ => sq_nonneg _)
  rw [cross_norm, Finset.sum_congr rfl (fun _ hk => h.rectangle s f hj hk),
    Finset.sum_const,nsmul_eq_mul] at e
  exact e

/-- This inequality involves the two Gram matrices only. -/
theorem Class.energy (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : Rect (shift (gram X) d) F) :
    (T.card:ℤ) * (F.card:ℤ)^2 ≤ boxSum (gram X) F := by
  by_cases t : T.Nonempty
  · obtain ⟨j,hj⟩ := t
    apply (h.signed_budget s f hj).trans
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => ?_
    rcases pm_mul (s i j) (s u j) with e|e
    · simpa [e] using le_abs_self (gram X i u)
    simpa [e] using neg_le_abs (gram X i u)
  simp only [Finset.not_nonempty_iff_eq_empty.mp t,Finset.card_empty,Nat.cast_zero,
    zero_mul,boxSum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun u _ => abs_nonneg _

theorem Class.thin (h : Class (gram Xᵀ) d T) (s : Signs X)
    (f : Rect (shift (gram X) d) F) (ne : F.Nonempty)
    (x : ℤ) (flat : ∀ i ∈ F, ∀ u ∈ F, i ≠ u → |gram X i u| ≤ x) :
    (T.card:ℤ) * F.card ≤ n + ((F.card:ℤ)-1)*x := by
  have one (i) (hi : i ∈ F) : ∑ u ∈ F, |gram X i u| ≤ (n:ℤ) + ((F.card:ℤ)-1)*x := by
    rw [← Finset.add_sum_erase _ _ hi,gram_diag s,abs_of_nonneg (Nat.cast_nonneg _)]
    have e := Finset.sum_le_sum (s:=F.erase i) (fun u hu =>
      flat i hi u (Finset.mem_of_mem_erase hu) (Ne.symm (Finset.mem_erase.mp hu).1))
    rw [Finset.sum_const,nsmul_eq_mul] at e
    have card : ((F.erase i).card:ℤ) = F.card - (1:ℤ) := by
      have := Finset.card_erase_add_one hi
      omega
    rw [card] at e
    exact add_le_add_right e _
  have e := Finset.sum_le_sum one
  rw [Finset.sum_const,nsmul_eq_mul] at e
  have a := (h.energy s f).trans e
  rw [sq,← mul_assoc,mul_comm _ ((n:ℤ) + _)] at a
  exact le_of_mul_le_mul_right a (by exact_mod_cast Finset.card_pos.mpr ne)

end Exact.Fibre
