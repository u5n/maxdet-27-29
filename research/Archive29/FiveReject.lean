import Archive29.FiveAlgebra

/-!
# Three of the four five-class leaves are impossible

The compressed columns of each losing leaf must satisfy one homogeneous
linear equation, checked on the finite energy shell. Multiplying this
equation by the first coordinate and summing contradicts the exact Gram
moments. The two leaves with shape (19,4,3,2,1) share the same equation.
-/
namespace Types29
open Exact Matrix Finset

namespace Five

def linear (u : Vector) (a b c d e : ℤ) :=
  u 0*a + u 1*b + u 2*c + u 3*d + u 4*e

def predicate (Q : Sq 5) (t : ℤ) (u : Vector) : Check := fun a b c d e =>
  if quadratic Q a b c d e = t then decide (linear u a b c d e = 0) else true

def required (s : Vector) (C : Sq 5) (u : Vector) :=
  linear u (moment s C 0 0) (moment s C 1 0) (moment s C 2 0)
    (moment s C 3 0) (moment s C 4 0)

theorem reject {s : Vector} {C Q : Sq 5} {t : ℤ} {u : Vector}
    {X : Sq 29} {f : I → J} (h : Model X f s C)
    (ok : Certificate s C Q t) (nz : t ≠ 0)
    (shell : test s (predicate Q t u) = true) (miss : required s C u ≠ 0) : False := by
  have eq (j : I) : linear u (values X f j 0) (values X f j 1)
      (values X f j 2) (values X f j 3) (values X f j 4) = 0 := by
    have a := tested h shell j
    rw [predicate,quadratic_eq,energy h ok nz,ite_eq_left rfl,decide_eq_true_eq] at a
    exact a
  have z : ∑ j, linear u (values X f j 0) (values X f j 1)
      (values X f j 2) (values X f j 3) (values X f j 4) * values X f j 0 = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [eq,zero_mul])
  simp only [linear,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,moments h] at z
  exact miss z

def Q323 : Sq 5 :=
  !![1445,3332,4403,3689,2499;
     3332,-2497,-13601,-2107,2730;
     4403,-13601,-7233,-13524,539;
     3689,-2107,-13524,-3867,-12320;
     2499,2730,539,-12320,-1021]

def Q335 : Sq 5 :=
  !![1739,3290,3619,2072,2331;
     3290,-2875,-14385,3920,4410;
     3619,-14385,-4601,4312,4851;
     2072,3920,4312,81,-13937;
     2331,4410,4851,-13937,-1651]

def Q328 : Sq 5 :=
  !![407,518,770,847,777;
     518,48,980,1078,-3290;
     770,980,-724,-3486,1470;
     847,1078,-3486,-1145,1617;
     777,-3290,1470,1617,-1573]

def common : Vector := ![-1,-1,2,0,7]
def other : Vector := ![-9,-4,14,-1,35]

theorem cert323 : Certificate s323 C323 Q323 104329 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q323 + C323 * diagonal s323 * Q323) z.1 z.2 = ((104329:ℤ) • C323) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem cert335 : Certificate s335 C335 Q335 112225 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q335 + C335 * diagonal s335 * Q335) z.1 z.2 = ((112225:ℤ) • C335) z.1 z.2 := by decide +kernel
  exact tt (i,j)

theorem cert328 : Certificate s328 C328 Q328 26896 := by
  unfold Certificate
  ext i j
  have tt : ∀ z : J × J,
    ((28:ℤ) • Q328 + C328 * diagonal s328 * Q328) z.1 z.2 = ((26896:ℤ) • C328) z.1 z.2 := by decide +kernel
  exact tt (i,j)

end Five
open Five
variable {X : Sq 29} {f : I → J}

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

theorem reject323 (h : Model X f s323 C323) : False :=
  reject (u:=common) h cert323 (by decide) (by decide +kernel) (by decide +kernel)

theorem reject335 (h : Model X f s335 C335) : False :=
  reject (u:=common) h cert335 (by decide) (by decide +kernel) (by decide +kernel)

theorem reject328 (h : Model X f s328 C328) : False :=
  reject (u:=other) h cert328 (by decide) (by decide +kernel) (by decide +kernel)

#print axioms reject323
#print axioms reject335
#print axioms reject328

end Types29
