import Order29.Fibres

/-!
# Row combinations as exact modular certificates

A coefficient vector selecting one or two coordinates modulo an arbitrary
integer gives, respectively, a forced row or two linked rows.  No primality
assumption is needed.  The bound on the coordinates of a small kernel vector
is important for both inferences.  Modulus zero means an exact identity.
-/
namespace Exact.Fibre
open Matrix
variable {n : ℕ} {M A G H X : Sq n} {q t r d a : ℤ}
  {i u j : Idx n} {z v w : Idx n → ℤ} {T F : SetI n}

/-- A modular certificate that the indicated linear form is in the row span. -/
def RowCert (M : Sq n) (q : ℤ) (z w : Idx n → ℤ) :=
  ∀ b, q ∣ (∑ l, z l * M l b) - w b

def unit (i : Idx n) (t : ℤ) (b : Idx n) : ℤ := if b = i then t else 0

theorem RowCert.annul (h : RowCert M q z w) (s : SmallZero M v) :
    q ∣ ∑ b, w b * v b := by
  have e : ∑ b, (∑ l, z l * M l b) * v b = 0 := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, s.2, mul_zero, Finset.sum_const_zero]
  have h' : q ∣ ∑ b, ((∑ l, z l * M l b) - w b) * v b :=
    Finset.dvd_sum (fun b _ => dvd_mul_of_dvd_left (h b) _)
  simp only [sub_mul,Finset.sum_sub_distrib,e,zero_sub,dvd_neg] at h'
  exact h'

theorem small_dvd {b : ℤ} (hb : -1 ≤ b ∧ b ≤ 1) (nt : ¬ q ∣ t)
    (h : q ∣ t * b) : b = 0 := by
  obtain e | e | e : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  · simp [e,nt] at h
  · exact e
  · simp [e,nt] at h

theorem RowCert.force (h : RowCert M q z (unit i t)) (nt : ¬ q ∣ t) : Forced M i := by
  intro v s
  apply small_dvd (s.1 i) nt
  simpa [unit,ite_mul] using h.annul s

theorem RowCert.link (h : RowCert M q z (unit i t + unit u r))
    (nt : ¬ q ∣ t) (nr : ¬ q ∣ r) : Linked M i u := by
  intro v s
  have eq : q ∣ t * v i + r * v u := by
    simpa [unit,ite_mul,add_mul,Finset.sum_add_distrib] using h.annul s
  constructor
  · intro e
    apply small_dvd (s.1 u) nr
    simpa [e] using eq
  · intro e
    apply small_dvd (s.1 i) nt
    simpa [e] using eq

theorem Linked.refl (M : Sq n) (i : Idx n) : Linked M i i := fun _ _ => Iff.rfl
theorem Linked.symm (h : Linked M i u) : Linked M u i := fun v s => (h v s).symm
theorem Linked.trans (h : Linked M i u) (h' : Linked M u j) :
    Linked M i j := fun v s => (h v s).trans (h' v s)

theorem Linked.force (h : Linked M i u) (f : Forced M i) : Forced M u :=
  fun v s => (h v s).mp (f v s)

/-- Isolated vertices in the graph of nonzero deviations from the common
off-diagonal entry are an especially simple source of classes. -/
def Isolated (G : Sq n) (d a : ℤ) (i : Idx n) : Prop :=
  ∀ b, shift G d i b = a

theorem class_of_columns (h : ∀ j ∈ T, ∀ l, shift H d l j = a) : Class H d T :=
  fun _ hj _ hk l => (h _ hj l).trans (h _ hk l).symm

theorem class_of_isolated (sym : Hᵀ = H) (h : ∀ j ∈ T, Isolated H d a j) : Class H d T := by
  apply class_of_columns (a:=a)
  intro j hj l
  have e : H l j = H j l := congrArg (fun A : Sq n => A j l) sym
  rw [← h j hj l]
  simp only [shift,Matrix.of_apply,e,eq_comm]

/-- The sum of a kernel vector is zero if one shifted row is constant and nonzero. -/
theorem Isolated.sum_zero (h : Isolated G d a i) (ha : a ≠ 0)
    (s : SmallZero (shift G d) v) : ∑ u, v u = 0 := by
  have e := s.2 i
  unfold Isolated at h
  simp only [h,← Finset.mul_sum] at e
  exact (mul_eq_zero.mp e).resolve_left ha

/-- Cancel the constant part and a nonzero scalar before doing modular
elimination. In particular, order 29 uses the decomposition G - 28 I = J + 4 A. -/
theorem Isolated.strip (h : Isolated G d a i) (ha : a ≠ 0)
    (hr : r ≠ 0) (dec : ∀ l b, shift G d l b = a + r * A l b)
    (s : SmallZero (shift G d) v) : SmallZero A v := by
  refine ⟨s.1, fun l => ?_⟩
  have e := s.2 l
  simp only [dec,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    h.sum_zero ha s,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left hr

theorem Isolated.force (h : Isolated G d a i) (ha : a ≠ 0)
    (hr : r ≠ 0) (dec : ∀ l b, shift G d l b = a + r * A l b)
    (f : Forced A u) : Forced (shift G d) u :=
  fun v s => f v (h.strip ha hr dec s)

theorem Isolated.link (h : Isolated G d a i) (ha : a ≠ 0)
    (hr : r ≠ 0) (dec : ∀ l b, shift G d l b = a + r * A l b)
    (f : Linked A u j) : Linked (shift G d) u j :=
  fun v s => f v (h.strip ha hr dec s)

/-- A leaf alone forces its unique neighbour. This certificate does not
depend on a modulus or the size of the nonzero deviation. -/
theorem leaf (h : M i u ≠ 0) (hz : ∀ b, b ≠ u → M i b = 0) : Forced M u := by
  intro v s
  have e := s.2 i
  rw [Finset.sum_eq_single u (fun b _ hb => by rw [hz b hb,zero_mul]) (by simp)] at e
  exact (mul_eq_zero.mp e).resolve_left h

theorem capacity29 {Y : Sq 29} {D E : SetI 29} {B : Sq 29} {l : Idx 29}
    (s : Signs Y) (iso : Isolated (gram Y) 28 1 l)
    (dec : ∀ b c, shift (gram Y) 28 b c = 1 + 4 * B b c)
    (ht : ∀ j ∈ D, Isolated (gram Yᵀ) 28 1 j)
    (hf : ∀ i ∈ E, Forced B i) :
    E.card * D.card ≤ 28 + D.card := by
  have cls := class_of_isolated (H:=gram Yᵀ) (by simp [gram,Matrix.transpose_mul]) ht
  have b := cls.capacity s (F:=E)
    (fun u hu => iso.force (by decide) (by decide : (4:ℤ) ≠ 0) dec (hf u hu)) (by decide)
  norm_num [sub_mul] at b
  omega

theorem agreement29 {Y : Sq 29} {D : SetI 29} {B : Sq 29} {l i u : Idx 29}
    (s : Signs Y) (iso : Isolated (gram Y) 28 1 l)
    (dec : ∀ b c, shift (gram Y) 28 b c = 1 + 4 * B b c)
    (ht : ∀ j ∈ D, Isolated (gram Yᵀ) 28 1 j)
    (hf : Linked B i u) :
    2 * (D.card:ℤ) ≤ 29 + |gram Y i u| := by
  have cls := class_of_isolated (H:=gram Yᵀ) (by simp [gram,Matrix.transpose_mul]) ht
  exact cls.agreement s (iso.link (by decide) (by decide : (4:ℤ) ≠ 0) dec hf)

end Exact.Fibre
