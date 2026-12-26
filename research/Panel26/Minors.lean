import Panel26.Frame

/-!
# Integral rank-one factorization by complementary minors

The minors are signed determinants of matrices which replace the three
unselected rows by two fixed coordinate rows and one variable coordinate
row. Their pairwise products have a common square factor. This proves
integral factorization directly, including the degenerate minors.
-/
namespace Panel26.Anchor
open Exact Matrix
variable {X : Sq 29} {T : SetN 29}

theorem oriented (X : Sq 29) (T : SetN 29) (i j : I) (t u : ℤ) :
    Pi.single i t ⬝ᵥ ((2*u) • D X T j) =
    2*(27*(t*u*B X T i j)+(t*b X T i)*(u*b X T j)) := by
  rw [single_dotProduct,Pi.smul_apply,smul_eq_mul,D,symmetric X T j i]
  ring

namespace Frame
variable (F : Frame X T)

def minorAt (u v w k : I) : ℤ :=
  (Missing.replace X u v w (Pi.single F.i F.A) (Pi.single F.j F.C) (Pi.single k 1)).det

set_option maxHeartbeats 1000000 in
theorem projected (k l : I) :
    triple ((2*F.A) • D X T F.i) ((2*F.C) • D X T F.j) ((2*1:ℤ) • D X T l)
      (Pi.single F.i F.A) (Pi.single F.j F.C) (Pi.single k 1) =
    8*2916*F.S k l := by
  have e : 4*F.S k l = (27+F.a^2+F.c^2)*(B X T k l-F.p k*F.p l-F.q k*F.q l) +
      (b X T k-F.a*F.p k-F.c*F.q k)*(b X T l-F.a*F.p l-F.c*F.q l) := by
    rw [← F.scale,← F.two_d,← F.two_d,S]
    ring
  have rev : B X T F.j F.i = 0 := by rw [symmetric,F.ac]
  have pk : F.A * B X T k F.i = F.p k := by rw [symmetric];rfl
  have qk : F.C * B X T k F.j = F.q k := by rw [symmetric];rfl
  simp only [triple,minor,oriented]
  simp only [pm_sq F.sa,pm_sq F.sc,F.toData.diag,
    F.ac,rev,mul_zero,mul_one,one_mul,F.va,F.vc,pk,qk,← F.pe,← F.qe]
  linear_combination -5832*e

theorem product {u v w : I} (M : Missing T u v w) (nz : X.det ≠ 0) (k l : I) :
    F.minorAt u v w k * F.minorAt u v w l = 66348075739774976^2 * F.S k l := by
  let V := Missing.replace X u v w (Pi.single F.i F.A) (Pi.single F.j F.C) (Pi.single k 1)
  have e := M.evaluate _ _ _ (F.toData.nullD F.i F.A) (F.toData.nullD F.j F.C)
    (F.toData.nullD l 1) V (M.same _ _ _)
  have ri : V u = Pi.single F.i F.A := by funext j;simp [V,Missing.replace]
  have rj : V v = Pi.single F.j F.C := by funext j;simp [V,Missing.replace,Ne.symm M.ij]
  have rk : V w = Pi.single k 1 := by funext j;simp [V,Missing.replace,Ne.symm M.ik,Ne.symm M.jk]
  rw [ri,rj,rk,F.projected,M.scaled (F.toData.projection _ F.A)
    (F.toData.projection _ F.C) (F.toData.projection _ 1),
    panel_volume F.signs nz F.size F.plain] at e
  change F.minorAt u v w k * (756^3 * F.minorAt u v w l) = _ at e
  linarith only [e]

theorem factor (nz : X.det ≠ 0) :
    ∃ s : Row, ∀ k l, F.S k l = s k * s l := by
  obtain ⟨u,v,w,M⟩ := missing F.size
  have div (k : I) : 66348075739774976 ∣ F.minorAt u v w k := by
    rw [← Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)]
    exact ⟨F.S k k,by rw [sq (F.minorAt u v w k),F.product M nz]⟩
  choose s hs using div
  refine ⟨s,fun k l => ?_⟩
  have e := F.product M nz k l
  rw [hs k,hs l] at e
  linarith only [e]

#print axioms factor
end Frame
end Panel26.Anchor
