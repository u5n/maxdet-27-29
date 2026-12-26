import Order29.Panel.Data

/-!
# Integral rank-two projection

The matrix D is 1540 times the orthogonal projection off the selected
rows.  We prove the needed identities over the integers, including the
three-column determinantal relation.  We do not assume a basis for the
rational nullspace and do not import a numerical rank computation.
-/
namespace Exact.DoublePanel
open Matrix hiding col
open Exact.Panel (col inner)
variable {X : Sq 29} {T : SetN 29} {i j k l : I}

def D (X : Sq 29) (T : SetN 29) : Sq 29 :=
  Matrix.of fun j k => (if j=k then 1540 else 0) - 55*inner X T j k + col X T j * col X T k

theorem dsym (X : Sq 29) (T : SetN 29) (j k : I) : D X T j k = D X T k j := by
  simp only [D,of_apply]
  rw [sym X T j k,mul_comm (col X T j)]
  simp only [eq_comm]

theorem Data.diagonal (h : Data X T) (j : I) : D X T j j = 55 + col X T j ^ 2 := by
  simp [D,h.diag,sq]

theorem off (ne : j ≠ k) : D X T j k = col X T j * col X T k - 55 * inner X T j k := by
  rw [D,of_apply,ite_eq_right ne]
  ring

theorem Data.ortho (h : Data X T) (hi : i ∈ T) (k : I) :
    (X * D X T) i k = 0 := by
  have e (j : I) : X i j * D X T j k =
      (if j=k then 1540 * X i j else 0) -
      55 * (X i j * inner X T j k) + (X i j * col X T j) * col X T k := by
    simp only [D, of_apply]
    split <;> ring
  simp only [Matrix.mul_apply,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,← Finset.mul_sum,← Finset.sum_mul,
    h.line hi,h.contract hi]
  ring

theorem Data.annihilate (h : Data X T) (j : I) :
    ∑ k, col X T k * D X T k j = 0 := by
  simp only [col,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun _ hi => h.ortho hi j

theorem Data.zero (h : Data X T) (j k : I) :
    ∑ l, inner X T j l * D X T l k = 0 := by
  simp only [inner,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  exact Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ (h.ortho hi k)

theorem Data.project (h : Data X T) (j k : I) :
    ∑ l, D X T j l * D X T k l = 1540 * D X T j k := by
  have e (l : I) : D X T j l * D X T k l =
      (if l=j then 1540 * D X T l k else 0) - 55*(inner X T j l * D X T l k) +
      col X T j * (col X T l * D X T l k) := by
    rw [dsym X T k l]
    change ((if j=l then 1540 else 0) - 55 * inner X T j l + col X T j * col X T l) * _ = _
    by_cases e : j=l
    · subst l; simp only [↓reduceIte];ring
    · simp only [ite_eq_right e,ite_eq_right (Ne.symm e)];ring
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte,← Finset.mul_sum,h.zero,h.annihilate,
    mul_zero,sub_zero,add_zero]

/-- Equal panel sums and scalar product −1 force identical columns of D. -/
theorem Data.tied (h : Data X T) (ne : j ≠ k)
    (c : col X T j = col X T k) (ip : inner X T j k = -1) (l : I) :
    D X T j l = D X T k l := by
  have eq : ∑ v, (D X T j v - D X T k v)^2 = 0 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [sq, mul_assoc, ← Finset.mul_sum,h.project,h.diagonal,off ne,ip,c]
    ring
  have e := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun v => (D X T j v - D X T k v)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
  rw [eq] at e
  nlinarith

theorem Data.two_rows (h : Data X T) :
    ∃ x y u v : V, ∀ a b, X.det * D X T a b = x a * u b + y a * v b := by
  obtain ⟨r,s,ne,hr,hs,all⟩ := last_two (s:=T) (by rw [h.size])
  refine ⟨fun a => X.adjugate a r,fun a => X.adjugate a s,
    fun b => (X * D X T) r b,fun b => (X * D X T) s b,?_⟩
  intro a b
  have e := congrArg (fun A : Sq 29 => A a b)
    (show X.adjugate * (X * D X T) = X.det • D X T by
      rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul])
  simp only [Matrix.smul_apply,smul_eq_mul] at e
  rw [← e,Matrix.mul_apply,← all,Finset.sum_insert (by simp [ne,hr]), Finset.sum_insert hs,
    Finset.sum_eq_zero (fun i hi => mul_eq_zero_of_right _ (h.ortho hi _)),add_zero]

private def minor (M : Sq 29) (a b c : I) :=
  M a a * (M b b * M c c - M b c * M c b) -
  M a b * (M b a * M c c - M b c * M c a) +
  M a c * (M b a * M c b - M b b * M c a)

theorem Data.rank (h : Data X T) (j k l : I) :
    (D X T j j * D X T k k - D X T j k ^ 2) *
      (D X T j j * D X T l l - D X T j l ^ 2) =
    (D X T j j * D X T k l - D X T j k * D X T j l)^2 := by
  have sing : minor (D X T) j k l = 0 := by
    obtain ⟨x,y,u,v,rep⟩ := h.two_rows
    have m : minor (X.det • D X T) j k l = 0 := by
      simp only [minor,Matrix.smul_apply,smul_eq_mul,rep]
      ring
    have factor : minor (X.det • D X T) j k l = X.det^3 * minor (D X T) j k l := by
      simp only [minor,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [factor] at m
    exact (mul_eq_zero.mp m).resolve_left (pow_ne_zero _ h.nz)
  rw [minor,dsym X T l k,dsym X T k j,dsym X T l j] at sing
  linear_combination D X T j j * sing

end Exact.DoublePanel
