import Panel26.Volume
import Panel26.AnchorAlgebra

/-!
# Three replacement rows and an integral projection

Write D = 27 B + b bᵀ. The integral rows of 2D are 756 times the
orthogonal projections of coordinate vectors. The coefficient 756
avoids all divisions in a Cauchy–Binet identity for three minors.
-/
namespace Panel26
open Exact Matrix Finset

variable {X : Sq 29} {T : SetN 29} {i j k l : I}

def Scale (X : Sq 29) (T : SetN 29) (x y : Row) : Prop :=
  ∃ c : Row, ∀ a, y a = 756 * x a + ∑ t ∈ T, c t * X t a

theorem Missing.scaled (m : Missing T i j k) {x y z p q r : Row}
    (a : Scale X T x p) (b : Scale X T y q) (c : Scale X T z r) :
    (Missing.replace X i j k p q r).det = 756^3 * (Missing.replace X i j k x y z).det := by
  let A := Missing.replace X i j k x y z
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  obtain ⟨h,hh⟩ := c
  let L (u : I) (d : Row) : Row := fun v =>
    (if v=u then 756 else 0) + (if v∈T then d v else 0)
  let U : Sq 29 := Missing.replace 1 i j k (L i f) (L j g) (L k h)
  have row (u : I) (hu : u ∈ T) : U u = (1 : Sq 29) u := m.same _ _ _ _ hu
  have nv : i ∉ T ∧ j ∉ T ∧ k ∉ T :=
    ⟨fun e => (m.apart e).1 rfl,fun e => (m.apart e).2.1 rfl,fun e => (m.apart e).2.2 rfl⟩
  have uni : vol U T = 1 := by
    unfold vol
    rw [show U.submatrix (ix (s:=T)) ix = 1 by
      ext u v
      change U u.val v.val = (1 : Matrix (↥T) (↥T) ℤ) u v
      rw [row _ u.property,Matrix.one_apply,Matrix.one_apply]
      simp only [Subtype.ext_iff]]
    exact det_one
  have tri (u : I) (hu : u ∈ T) : U u i = 0 ∧ U u j = 0 ∧ U u k = 0 := by
    obtain ⟨ui,uj,uk⟩ := m.apart hu
    simp [row u hu,ui,uj,uk]
  have ud : U.det = 756^3 := by
    rw [m.corner U tri,uni]
    simp [U,Missing.replace,L,nv.1,nv.2.1,nv.2.2,m.ij,m.ik,m.jk,
      Ne.symm m.ij,Ne.symm m.ik,Ne.symm m.jk]
  have line (u : I) (d : Row) (v : I) :
      ∑ t, L u d t * A t v = 756 * A u v + ∑ t ∈ T, d t * X t v := by
    simp only [L,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      mem_univ,↓reduceIte,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [sum_congr (s₁ := T) rfl (fun t ht => congrArg (fun w : Row => d t * w v)
      (show A t = X t from m.same _ _ _ t ht))]
  have e : U*A = Missing.replace X i j k p q r := by
    ext u v
    rw [Matrix.mul_apply]
    by_cases ui : u=i
    · subst u
      rw [show U i = L i f by funext t;simp [U,Missing.replace],line]
      simp [A,Missing.replace,hf]
    by_cases uj : u=j
    · subst u
      rw [show U j = L j g by funext t;simp [U,Missing.replace,ui],line]
      simp [A,Missing.replace,hg,ui]
    by_cases uk : u=k
    · subst u
      rw [show U k = L k h by funext t;simp [U,Missing.replace,ui,uj],line]
      simp [A,Missing.replace,hh,ui,uj]
    have ut : u ∈ T := by
      by_contra hu
      have e := Finset.mem_compl.mpr hu
      simp [m.complement,ui,uj,uk] at e
    rw [row u ut]
    simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    simp [A,Missing.replace,ui,uj,uk]
  rw [← e,det_mul,ud]

namespace Anchor

def D (X : Sq 29) (T : SetN 29) (i : I) : Row :=
  fun j => 27 * B X T i j + b X T i * b X T j

theorem Data.atB (h : Data X T) (i) (hl : l ∈ T) :
    X l ⬝ᵥ B X T i = - b X T i := by
  have e (z) : X l z * B X T i z =
      (if z=i then 14*X l i else 0) - X l z * u X T z i := by
    rw [symmetric X T i z]
    by_cases q : z=i
    · subst z;simp [B];ring
    simp [B,q]
  rw [dotProduct,sum_congr rfl (fun z _ => e z),sum_sub_distrib,h.transform hl]
  simp

theorem Data.nullD (h : Data X T) (i : I) (t : ℤ) : Null X T ((2*t) • D X T i) := by
  intro l hl
  have eq : D X T i = (27:ℤ) • B X T i + b X T i • b X T := rfl
  rw [dotProduct_smul,eq,dotProduct_add,dotProduct_smul,dotProduct_smul,
    h.atB i hl,show X l ⬝ᵥ b X T = 27 from h.line hl]
  simp only [smul_eq_mul]
  ring

theorem Data.projection (h : Data X T) (i : I) (t : ℤ) :
    Scale X T (Pi.single i t) ((2*t) • D X T i) := by
  refine ⟨fun l => t*(b X T i - 27*X l i),fun j => ?_⟩
  have e (l : I) : t*(b X T i - 27*X l i)*X l j =
      (t*b X T i)*X l j - (27*t)*(X l i*X l j) := by ring
  rw [sum_congr rfl (fun l _ => e l),sum_sub_distrib,← mul_sum,← mul_sum,
    ← Exact.Panel.col,← Exact.Panel.inner,← h.two_b,← h.two_u]
  simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul,D,B,Matrix.of_apply]
  by_cases a : i=j
  · subst j;simp;ring
  simp [a,Ne.symm a];ring

end Anchor

end Panel26
