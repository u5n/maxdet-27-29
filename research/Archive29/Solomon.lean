import Archive29.SolomonValues

/-!
# Two-sided rigidity of the Solomon Gram

The 5 by 5 matrix V is the map between class sums. It squares to
28 I + diag(s) C. A left multiplier cancels V over the integers.
Thus the class sums in reverse orientation are prescribed as well.
-/
namespace Types29
open Exact Matrix Finset

namespace Five

private def K : Sq 5 :=
  !![-40,0,-60,-60,-360;
     0,64,-64,-64,128;
     -10,-48,73,-87,54;
     -10,-48,-87,73,54;
     -20,32,18,18,44]

private theorem left : K * V = (640:ℤ) • (1 : Sq 5) := by
  ext i j
  have tt : ∀ z : J × J,
    (K * V) z.1 z.2 = ((640:ℤ) • (1 : Sq 5)) z.1 z.2 := by decide +kernel
  exact tt (i,j)

private theorem sq : V * V = (28:ℤ) • (1 : Sq 5) + diagonal s320 * C320 := by
  ext i j
  have tt : ∀ z : J × J,
    (V * V) z.1 z.2 = ((28:ℤ) • (1 : Sq 5) + diagonal s320 * C320) z.1 z.2 := by decide +kernel
  exact tt (i,j)

private theorem balance : diagonal s320 * Vᵀ = V * diagonal s320 := by
  ext i j
  have tt : ∀ z : J × J,
    (diagonal s320 * Vᵀ) z.1 z.2 = (V * diagonal s320) z.1 z.2 := by decide +kernel
  exact tt (i,j)

private theorem cancel {n : ℕ} {A B : Matrix J (Fin n) ℤ} (e : V*A = V*B) :
    A = B := by
  have t := congrArg (fun D : Matrix J (Fin n) ℤ => K*D) e
  simp only [← Matrix.mul_assoc,left,Matrix.smul_mul,Matrix.one_mul] at t
  ext i j
  exact mul_left_cancel₀ (show (640:ℤ) ≠ 0 by decide)
    (congrArg (fun D : Matrix J (Fin n) ℤ => D i j) t)

variable {X : Sq 29} {f g : I → J}

theorem Signature.reverse (u : Signature X f g) (h : Model X f s320 C320) :
    Signature Xᵀ g f := by
  apply signature_eq.mpr
  apply cancel
  have e := signature_eq.mp u
  unfold aggregate at e ⊢
  rw [← Matrix.mul_assoc,← e,Matrix.mul_assoc,← Exact.gram,h.gram_eq,
    ← Matrix.mul_assoc V V,sq,← h.counts,← inc_gram]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]

theorem Signature.counts (u : Signature X f g) (h : Model X f s320 C320) :
    sizes g = s320 := by
  have e := signature_eq.mp u
  have w := signature_eq.mp (u.reverse h)
  unfold aggregate at e w
  have t : X * inc g = inc f * Vᵀ := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using
      congrArg Matrix.transpose w
  have eq : V * diagonal (sizes g) = V * diagonal s320 := by
    rw [← inc_gram,← Matrix.mul_assoc,← e,Matrix.mul_assoc,t,← Matrix.mul_assoc,
      inc_gram,h.counts,balance]
  have d := cancel eq
  funext a
  simpa only [Matrix.diagonal_apply_eq] using
    congrArg (fun M : Sq 5 => M a a) d

theorem Signature.dual (u : Signature X f g) (h : Model X f s320 C320) :
    Model Xᵀ g s320 C320 :=
  ⟨trans_sign h.signs,by rw [Matrix.det_transpose];exact h.nz,u.counts h,u.gram h⟩

end Five
open Five
variable {X : Sq 29} {f : I → J}

structure SolomonFrame (X : Sq 29) (f g : I → J) : Prop where
  rows : Model X f s320 C320
  cols : Model Xᵀ g s320 C320
  forward : Signature X f g
  backward : Signature Xᵀ g f

theorem frame320 (h : Model X f s320 C320) (col : ∀ j, ∏ i, X i j = 1) :
    ∃ g : I → J, SolomonFrame X f g := by
  obtain ⟨g,u⟩ := signature h col
  exact ⟨g,h,u.dual h,u,u.reverse h⟩

theorem opposite320 (h : Model X f s320 C320) (col : ∀ j, ∏ i, X i j = 1) :
    ∃ g : I → J, Model Xᵀ g s320 C320 := by
  obtain ⟨g,u⟩ := frame320 h col
  exact ⟨g,u.cols⟩

theorem dual320 (h : Model X f s320 C320) :
    ∃ (u : I → ℤ) (g : I → J), (∀ j, PM (u j)) ∧
      SolomonFrame (Matrix.of (fun i j => u j * X i j)) f g := by
  let u (j : I) := ∏ i, X i j
  let Y : Sq 29 := Matrix.of (fun i j => u j * X i j)
  have sign (j : I) : PM (u j) := pm_prod _ _ (fun i => h.signs i j)
  have col (j : I) : ∏ i, Y i j = 1 := by
    change ∏ i, u j * X i j = 1
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      pm_odd (sign j) (by decide)]
    exact pm_sq (sign j)
  have data : Model Y f s320 C320 := by
    refine ⟨fun i j => pm_mul (sign j) (h.signs i j),?_,h.counts,?_⟩
    · have d : Y.det = (∏ j, u j) * X.det := Matrix.det_mul_row u X
      rw [d]
      apply mul_ne_zero _ h.nz
      rcases pm_prod _ Finset.univ sign with a|a <;> rw [a] <;> decide
    rw [← h.gram_eq]
    ext i j
    rw [Exact.gram_entry,Exact.gram_entry]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [Y,Matrix.of_apply]
    rcases sign k with a|a <;> rw [a] <;> ring
  obtain ⟨g,p⟩ := frame320 data col
  exact ⟨u,g,sign,p⟩

#print axioms frame320
#print axioms opposite320
#print axioms dual320

end Types29
