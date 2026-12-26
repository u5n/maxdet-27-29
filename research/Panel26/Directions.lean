import Panel26.Moments
import Panel26.Minors
import Panel26.Divide

/-!
# Two integral affine solutions on the selected rows

The two isotropic combinations of d and the minor vector can be
divided by complementary factors of m. This replaces an unbounded
search for a three-dimensional complement by a short list of small
integer moments.
-/
namespace Panel26.Anchor.Frame
open Exact Matrix
variable {X : Sq 29} {T : SetN 29} {i : I} {F : Frame X T} {v : Row}

structure Axis (F : Frame X T) (r : ℤ) (K : Row) : Prop where
  pos : 0 < r
  norm : K ⬝ᵥ K = r^2
  pK : K ⬝ᵥ F.p = -r*F.a
  qK : K ⬝ᵥ F.q = -r*F.c
  bK : K ⬝ᵥ b X T = 13*r
  xK : ∀ i ∈ T, K ⬝ᵥ X i = r

structure Split (F : Frame X T) (r s : ℤ) (H K : Row) : Prop where
  first : Axis F s H
  second : Axis F r K
  mul : F.m = r*s
  sum : ∀ i, F.d i = r * H i + s * K i
  localEq : ∀ i, F.p i ^ 2 + F.q i ^ 2 = 1 + 4 * H i * K i

theorem Split.swap {r s : ℤ} {H K : Row} (h : Split F r s H K) : Split F s r K H := by
  refine ⟨h.second,h.first,h.mul.trans (mul_comm _ _),fun i => ?_,fun i => ?_⟩
  · rw [h.sum,add_comm]
  rw [h.localEq];ring

theorem Axis.shrink {g r : ℤ} {K : Row} (a : Axis F F.m (g • K))
    (hg : 0 < g) (hr : 0 < r) (m : F.m = g*r) : Axis F r K := by
  obtain ⟨_,norm,pk,qk,bk,xk⟩ := a
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,m] at norm pk qk bk xk
  refine ⟨hr,?_,?_,?_,?_,fun i hi => ?_⟩
  · apply mul_left_cancel₀ (show g^2 ≠ 0 by positivity)
    rw [mul_pow] at norm
    linear_combination norm
  · apply mul_left_cancel₀ hg.ne'
    linear_combination pk
  · apply mul_left_cancel₀ hg.ne'
    linear_combination qk
  · apply mul_left_cancel₀ hg.ne'
    linear_combination bk
  exact mul_left_cancel₀ hg.ne' (xk i hi)

theorem half_axis (eq : ∀ k l, F.S k l = v k*v l) {w : Row} {u : ℤ}
    (sg : PM u) (e : (2:ℤ) • w = F.d + u • v) : Axis F F.m w := by
  have h (x : Row) : 2*(w ⬝ᵥ x) = F.d ⬝ᵥ x + u*(v ⬝ᵥ x) := by
    rw [← smul_eq_mul,← smul_dotProduct,e,add_dotProduct,smul_dotProduct,smul_eq_mul]
  refine ⟨F.pos,?_,?_,?_,?_,fun i hi => ?_⟩
  · have n := congrArg (fun z : Row => z ⬝ᵥ z) e
    simp only [smul_dotProduct,dotProduct_smul,add_dotProduct,dotProduct_add,
      smul_eq_mul,F.dd,ss eq,ds eq,dotProduct_comm F.d v] at n
    rcases sg with s|s <;> rw [s] at n <;> linarith only [n]
  · have n := h F.p
    rw [F.dp,ps eq] at n
    linarith only [n]
  · have n := h F.q
    rw [F.dq,qs eq] at n
    linarith only [n]
  · have n := h (b X T)
    rw [F.db,bs eq] at n
    linarith only [n]
  have n := h (X i)
  rw [F.dx hi,xs eq hi] at n
  linarith only [n]

theorem parity {d s z : ℤ} (h : d^2-s^2 = 4*z) : 2 ∣ d+s ∧ 2 ∣ d-s := by
  have e (x : ℤ) : 2 ∣ x^2-x := by
    rcases Int.even_or_odd x with ⟨w,g⟩|⟨w,g⟩
    · exact ⟨w*(2*w-1),by rw [g];ring⟩
    exact ⟨w*(2*w+1),by rw [g];ring⟩
  have := e d
  have := e s
  omega

theorem four (eq : ∀ k l, F.S k l = v k*v l) (i : I) :
    F.d i^2 - v i^2 = F.m*(F.p i^2+F.q i^2-1) := by
  have e := eq i i
  rw [S,F.toData.diag] at e
  linear_combination e

theorem halves (eq : ∀ k l, F.S k l = v k*v l) :
    ∃ h k : Row, (∀ i, 2*h i = F.d i + v i) ∧ (∀ i, 2*k i = F.d i - v i) := by
  have d (i : I) : 2 ∣ F.d i + v i ∧ 2 ∣ F.d i - v i := by
    obtain ⟨t,e⟩ := F.mod4 i
    apply parity (z:=F.m*t)
    rw [four eq i,e];ring
  choose h hh using fun i => (d i).1
  choose k hk using fun i => (d i).2
  exact ⟨h,k,fun i => (hh i).symm,fun i => (hk i).symm⟩

variable {h k : Row}

theorem local_id (eq : ∀ u l, F.S u l = v u*v l)
    (a : ∀ i, 2*h i = F.d i + v i) (c : ∀ i, 2*k i = F.d i - v i) (i : I) :
    4*(h i*k i) = F.m*(F.p i^2+F.q i^2-1) := by
  rw [show 4*(h i*k i) = (2*h i)*(2*k i) by ring,a,c,← four eq]
  ring

theorem divisibility (eq : ∀ u l, F.S u l = v u*v l)
    (a : ∀ i, 2*h i = F.d i + v i) (c : ∀ i, 2*k i = F.d i - v i) :
    (∀ i, F.m ∣ h i*k i) ∧ (∀ i j, F.m ∣ h i*k j + h j*k i) := by
  constructor
  · intro i
    obtain ⟨t,g⟩ := F.mod4 i
    refine ⟨t,?_⟩
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    rw [local_id eq a c,g];ring
  intro i j
  obtain ⟨t,g⟩ := F.mod i j
  have e := eq i j
  rw [S,g] at e
  refine ⟨-t,?_⟩
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  rw [show 4*(h i*k j + h j*k i) = (2*h i)*(2*k j)+(2*h j)*(2*k i) by ring,
    a,a,c,c]
  linear_combination 2*e

theorem split (F : Frame X T) (nz : X.det ≠ 0) :
    ∃ r s : ℤ, ∃ H K : Row, r ≤ s ∧ Split F r s H K := by
  obtain ⟨v,e⟩ := F.factor nz
  obtain ⟨h,k,a,c⟩ := halves e
  obtain ⟨d,g⟩ := divisibility e a c
  obtain ⟨r,s,H,K,hr,hs,m,mh,mk⟩ := divide h k _ F.pos d g
  have u : Axis F F.m h :=
    half_axis e (u:=1) (.inl rfl) (by rw [one_smul];exact funext a)
  have w : Axis F F.m k :=
    half_axis e (u:=-1) (.inr rfl) (by rw [neg_one_smul,← sub_eq_add_neg];exact funext c)
  have hu : h = r • H := funext mh
  have kw : k = s • K := funext mk
  rw [hu] at u
  rw [kw] at w
  have f : Split F r s H K := by
    refine ⟨u.shrink hr hs m,w.shrink hs hr (m.trans (mul_comm _ _)),m,fun i => ?_,fun i => ?_⟩
    · rw [← mh,← mk]
      have := a i
      have := c i
      omega
    have y := local_id e a c i
    rw [mh,mk,m] at y
    apply mul_left_cancel₀ (show r*s ≠ 0 by positivity)
    linear_combination -y
  rcases le_total r s with o|o
  · exact ⟨r,s,H,K,o,f⟩
  exact ⟨s,r,K,H,o,f.swap⟩

#print axioms split
end Panel26.Anchor.Frame
