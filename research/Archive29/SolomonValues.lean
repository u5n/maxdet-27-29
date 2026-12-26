import Archive29.FiveAlgebra

/-!
# The five column types for the Solomon Gram

With column products oriented to +1 the scalar energy identity has only
five solutions. Pairing two such solutions gives the Solomon pattern on
the column Gram. The signs of the five types are fixed modulo four.
-/
namespace Types29.Five
open Exact Matrix Finset

def Q320 : Sq 5 :=
  !![900,1120,630,630,1540;
     1120,256,784,784,-6048;
     630,784,-3399,9401,1078;
     630,784,9401,-3399,1078;
     1540,-6048,1078,1078,-1916]

def V : Sq 5 :=
  !![-4,0,-6,-6,-18;
     0,2,-4,-4,4;
     -1,-3,1,-3,3;
     -1,-3,-3,1,3;
     -1,1,1,1,1]

def sig (j : J) : Vector := fun i => V i j

theorem cert320 : Certificate s320 C320 Q320 51200 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q320 + C320 * diagonal s320 * Q320) z.1 z.2 = ((51200:ℤ) • C320) z.1 z.2 := by decide +kernel
  exact tt (i,j)

def shell : Check := fun a b c d e =>
  if quadratic Q320 a b c d e = 51200 ∧ (a+b+c+d+e)%4=1 then
    decide (∃ j : J, a = V 0 j ∧ b = V 1 j ∧ c = V 2 j ∧ d = V 3 j ∧ e = V 4 j)
  else true

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 10000 in
theorem table : test s320 shell = true := by decide +kernel

theorem products : ∀ j k : J, score Q320 (sig j) (sig k) = 51200 * C320 j k :=
  by decide +kernel

variable {X : Sq 29} {f g : I → J}

theorem one_of_five (h : Model X f s320 C320) (j : I) (col : ∏ i, X i j = 1) :
    ∃ k, values X f j = sig k := by
  have d := pm_mod (fun i => X i j) Finset.univ (fun i => h.signs i j)
  rw [Finset.card_univ,Fintype.card_fin,col,← sum_values X f j] at d
  have m : (values X f j 0+values X f j 1+values X f j 2+values X f j 3+
      values X f j 4)%4 = 1 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at d
    norm_num at d
    omega
  have t := tested h table j
  rw [shell,quadratic_eq,energy h cert320 (by decide),
    ite_eq_left (And.intro rfl m),decide_eq_true_eq] at t
  obtain ⟨k,a,b,c,d,e⟩ := t
  refine ⟨k,?_⟩
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e

def Signature (X : Sq 29) (f g : I → J) := ∀ j, values X f j = sig (g j)

theorem signature (h : Model X f s320 C320) (col : ∀ j, ∏ i, X i j = 1) :
    ∃ g, Signature X f g := by
  choose g hg using fun j => one_of_five h j (col j)
  exact ⟨g,hg⟩

theorem Signature.gram (u : Signature X f g) (h : Model X f s320 C320) :
    Exact.gram Xᵀ = (28:ℤ) • (1 : Sq 29) + inc g * C320 * (inc g)ᵀ := by
  ext j k
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,entry]
  have t := pairing h cert320 (by decide) j k
  rw [u j,u k,products] at t
  linarith only [t]

theorem signature_eq : Signature X f g ↔ aggregate X f = V * (inc g)ᵀ := by
  have e (i : J) (j : I) : (V * (inc g)ᵀ) i j = V i (g j) := by
    simp [Matrix.mul_apply,inc]
  constructor
  · intro u
    ext i j
    rw [e]
    exact congrFun (u j) i
  intro eq j
  funext i
  rw [values,eq,e]
  rfl

#print axioms one_of_five
#print axioms Signature.gram

end Types29.Five
