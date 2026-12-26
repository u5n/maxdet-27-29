import Global29.ColumnFrame
import Global29.ColumnScan

/-! Distinct columns in a 27-by-29 sign realization have a mixed
complementary minor which satisfies the square and congruence tests. -/
namespace Global29.Column.Core
open Matrix Upper29
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

def complement (a : Core) (Y : YMat) :=
  Complement.residual Y (a.inverseᵀ*Y) (28*(a.q:ℤ))

namespace Frame

variable {a : Core} {Y : YMat}

theorem solves (h : a.Frame Y) (g : a.Good) :
    (Y*Yᵀ)*(a.inverseᵀ*Y)=(28*(a.q:ℤ)) • Y := by
  have eq := congrArg Matrix.transpose g.solve
  rw [transpose_mul,transpose_smul,transpose_one,← h.gram,transpose_mul,
    transpose_transpose] at eq
  rw [← Matrix.mul_assoc,eq,Matrix.smul_mul,Matrix.one_mul]

theorem transposed (h : a.Frame Y) (g : a.Good) :
    a.complement Y = (28*(a.q:ℤ)) • (1 : Exact.Sq 29) - (a.q:ℤ) • (Yᵀ*Y) +
      (a.aggregate Y)ᵀ*a.β*a.aggregate Y := by
  have sy : a.complement Y = (a.complement Y)ᵀ := by
    ext i j
    exact Complement.symmetric (h.solves g) (by have := g.pos;omega) i j
  rw [sy,complement,Complement.residual,transpose_sub,transpose_smul,transpose_one,
    transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,inverse,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    aggregate,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]
  abel

theorem exchange (h : a.Frame Y) (g : a.Good) (i j : J) :
    ((a.aggregate Y)ᵀ*a.β*a.aggregate Y) i j =
      total (fun k => a.cov (a.code Y i) k * digit (a.code Y j) k) 8 := by
  rw [Matrix.mul_apply,total_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.digit_eq g,Matrix.mul_apply,cov,total_fin]
  simp only [transpose_apply,β,Matrix.of_apply,h.digit_eq g]

theorem diagonal (h : a.Frame Y) (g : a.Good) (i : J) :
    a.complement Y i i = a.diag (a.code Y i) := by
  have norm : (Yᵀ*Y) i i = 27 := by
    rw [Matrix.mul_apply]
    have t (k) : Y k i * Y k i = 1 := by
      rcases h.sign k i with a|a <;> norm_num [a]
    simp [t]
  rw [h.transposed g,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.smul_apply,smul_eq_mul,smul_eq_mul,norm,Matrix.one_apply_eq,h.exchange g,diag]
  ring

theorem selected (h : a.Frame Y) (g : a.Good) (i : J) :
    a.code Y i ∈ a.start := by
  refine List.mem_filter.mpr ⟨h.member g i,decide_eq_true ?_⟩
  rw [← h.diagonal g]
  exact Complement.nonneg (h.solves g) (by have := g.pos;omega) i

theorem mass (h : a.Frame Y) (g : a.Good) (j : J) :
    (Short.total (a.code Y j):ℤ) = 256 + ∑ k, Y k j := by
  rw [total_eq (h.bounded g j)]
  simp only [h.digit_eq g,aggregate,Matrix.mul_apply,transpose_apply,F_apply,ite_mul,
    one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem dot_congr (h : a.Frame Y) (g : a.Good) (i j : J) :
    ∃ t : ℤ, (Yᵀ*Y) i j=27+(Short.total (a.code Y i):ℤ)-
      (Short.total (a.code Y j):ℤ)+4*t := by
  have sum : (4:ℤ) ∣ ∑ k, (Y k i*Y k j - (1+Y k i-Y k j)) := by
    apply Finset.dvd_sum
    intro k _
    rcases h.sign k i with e|e <;> rcases h.sign k j with z|z <;> rw [e,z] <;> decide
  obtain ⟨t,eq⟩ := sum
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib] at eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Nat.cast_ofNat] at eq
  refine ⟨t,?_⟩
  rw [h.mass g,h.mass g,Matrix.mul_apply]
  simp only [transpose_apply]
  omega

theorem remainder (h : a.Frame Y) (g : a.Good) {i j : J}
    (ne : i≠j) (al : a.aligned (a.code Y i)=true) :
    a.complement Y i j % ((4*a.q:ℕ):ℤ) = a.mixed (a.code Y i) (a.code Y j) := by
  obtain ⟨t,eq⟩ := h.dot_congr g i j
  rw [mixed_eq g.pos al (h.bounded g j),← h.exchange g,h.transposed g,
    Matrix.add_apply, Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    smul_eq_mul,smul_eq_mul,Matrix.one_apply_ne ne,eq]
  push_cast
  rw [show 28*(a.q:ℤ)*0-a.q*(27+(Short.total (a.code Y i):ℤ)-Short.total (a.code Y j)+4*t)+
      ((a.aggregate Y)ᵀ*a.β*a.aggregate Y) i j =
      (((a.aggregate Y)ᵀ*a.β*a.aggregate Y) i j - (a.q:ℤ) *
       (27+(Short.total (a.code Y i):ℤ)-Short.total (a.code Y j))) + (4*(a.q:ℤ))*(-t) by ring,
    Int.add_mul_emod_self_left]

theorem compatible (h : a.Frame Y) (g : a.Good) {i j : J}
    (ne : i≠j) (al : a.aligned (a.code Y i)=true) :
    a.away (a.code Y i) (a.code Y j) ≠ true := by
  have pos : 0 < 28*(a.q:ℤ) := by have := g.pos;omega
  obtain ⟨u,hu⟩ := Complement.minor_square (h.solves g) (by simp) i j
  rw [h.gram,g.det,Complement.symmetric (h.solves g) pos j i,← sq] at hu
  obtain ⟨b,hb⟩ := strip (by have := g.square;omega) hu
  have nn (k) : 0≤a.complement Y k k := Complement.nonneg (h.solves g) pos k
  unfold away
  apply empty_safe g.sf (by have := g.pos;omega) _ b (h.remainder g ne al)
  rw [← h.diagonal g,← h.diagonal g,Nat.cast_mul,Int.toNat_of_nonneg (nn i),
    Int.toNat_of_nonneg (nn j)]
  exact hb

end Frame
end Global29.Column.Core
