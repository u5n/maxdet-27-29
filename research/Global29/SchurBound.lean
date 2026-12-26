import Global29.SchurBorder
import Global29.SchurKernel

/-!
# A small weighted sum bound on every actual border

Absolute row sums of A−J bounded by 36 imply A ≤ 36 I + J.
The inverse of the latter matrix is (63 I − J)/2268. Cauchy
and integrality then bound ∑ zᵢ² by nine, where x = 1 + 4 z.
Only ∑ (3 zᵢ² + zᵢ) is needed by the enumerator.
-/
namespace Global29.Schur
open Matrix Exact Upper29

variable {A U : Sq 27} {W : ℤ}

def Narrow (A : Sq 27) := ∀ i, ∑ j, |A i j - 1| ≤ 36

private theorem dominate (a b c : ℤ) :
    2*(a*(c*b)) ≤ 2*a*b + |c-1| *a^2 + |c-1| *b^2 := by
  by_cases h : 0 ≤ c-1
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg h (sq_nonneg (a-b))]
  rw [abs_of_neg (lt_of_not_ge h)]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg (a+b))]

theorem narrow_form (sy : Aᵀ = A) (n : Narrow A) (b : Vec 27) :
    b ⬝ᵥ (A *ᵥ b) ≤ 36*(b ⬝ᵥ b) + (∑ i, b i)^2 := by
  let L (i j : Fin 27) := |A i j - 1| * b i^2
  have bound : ∑ i, ∑ j, L i j ≤ 36*(b ⬝ᵥ b) := by
    rw [dotProduct,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold L
    rw [← Finset.sum_mul,← sq]
    exact mul_le_mul_of_nonneg_right (n i) (sq_nonneg _)
  have z : 2 * (b ⬝ᵥ (A *ᵥ b)) ≤
      ∑ i, ∑ j, (2*b i*b j + L i j + L j i) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    unfold L
    rw [show A j i = A i j from congrArg (fun M : Sq 27 => M i j) sy]
    exact dominate _ _ _
  have eq : (∑ i, ∑ j, 2*b i*b j) = 2*(∑ i, b i)^2 := by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    ring
  simp only [Finset.sum_add_distrib] at z
  rw [eq,Finset.sum_comm (f := fun i j => L j i)] at z
  linarith

private def testVec (x : Vec 27) : Vec 27 := fun i => 63*x i - ∑ j, x j

private theorem test_eval (x : Vec 27) :
    36*(testVec x ⬝ᵥ testVec x) + (∑ i, testVec x i)^2 =
      2268*(testVec x ⬝ᵥ x) := by
  simp only [testVec,dotProduct,sub_mul,mul_sub,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring_nf
  simp only [← Finset.sum_mul]
  ring

theorem lower (sy : Aᵀ=A) (pd : A.PosDef) (n : Narrow A) (pw : 0 < W)
    (inv : A*U = W • (1 : Sq 27)) (x : Vec 27) :
    W*(testVec x ⬝ᵥ x) ≤ 2268*(x ⬝ᵥ (U *ᵥ x)) := by
  let y := U *ᵥ x
  let b := testVec x
  have ay : A *ᵥ y = W • x := by rw [show y=U *ᵥ x from rfl,mulVec_mulVec,inv,smul_mulVec,one_mulVec]
  have yb : y ⬝ᵥ (A *ᵥ b) = W*(b ⬝ᵥ x) := by
    rw [dotProduct_mulVec,← Matrix.mulVec_transpose,sy,ay,smul_dotProduct,smul_eq_mul,
      dotProduct_comm]
  have high : b ⬝ᵥ (A *ᵥ b) ≤ 2268*(b ⬝ᵥ x) :=
    (narrow_form sy n b).trans_eq (test_eval x)
  have z := pd.posSemidef.dotProduct_mulVec_nonneg ((2268:ℤ) • y - W • b)
  rw [star_trivial,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,ay] at z
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    yb,dotProduct_comm y x] at z
  change W*(b ⬝ᵥ x) ≤ 2268*(x ⬝ᵥ y)
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<2268*W by omega)
  nlinarith only [z,mul_le_mul_of_nonneg_left high (sq_nonneg W)]

private theorem profile_eval (z : Vec 27) :
    let x : Vec 27 := fun i => 1+4*z i
    testVec x ⬝ᵥ x = 972 + 288*(∑ i, z i) +
      1008*(∑ i, z i^2) - 16*(∑ i, z i)^2 := by
  simp only [testVec,dotProduct,sub_mul,add_mul,mul_add,mul_one,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sq]
  ring_nf
  simp only [← Finset.sum_mul]

theorem int_cost (x : ℤ) : -x^2 ≤ x ∧ x ≤ x^2 := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · constructor <;> nlinarith [show x ≤ -1 by omega]
  · norm_num
  constructor <;> nlinarith [show x ≥ 1 by omega]

theorem sum_cost {r : ℕ} (z : Vec r) :
    -(∑ i, z i^2) ≤ ∑ i, z i ∧ (∑ i, z i) ≤ ∑ i, z i^2 := by
  rw [← Finset.sum_neg_distrib]
  exact ⟨Finset.sum_le_sum (fun i _ => (int_cost _).1),
    Finset.sum_le_sum (fun i _ => (int_cost _).2)⟩

private theorem cs (z : Vec 27) : (∑ i, z i)^2 ≤ 27*(∑ i, z i^2) := by
  have h : 0 ≤ ∑ i, (27*z i - ∑ j, z j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,mul_pow,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  nlinarith only [h]

private theorem scalar {S N lo : ℤ} {f : ℕ} (trusted : 26105 ≤ lo)
    (cap : (29000-lo)*2268 ≤ 972000+288000*((f:ℤ)+1) ∨ 26941 ≤ lo ∧ 11 ≤ f)
    (low : -N ≤ S) (high : S ≤ N) (cs : S^2 ≤ 27*N)
    (a : 1000*(972+288*S+1008*N-16*S^2) < (29000-lo)*2268) :
    3*N+S ≤ f := by
  have b : N ≤ 19 := by nlinarith only [a,low,cs,trusted]
  have c : S^2 ≤ N^2 := by nlinarith only [mul_nonneg (show 0 ≤ N+S by omega) (show 0 ≤ N-S by omega)]
  have d : N ≤ 9 := by
    by_contra! h
    nlinarith only [a,low,c,trusted,mul_nonneg (show 0 ≤ 19-N by omega) (show 0 ≤ N-10 by omega)]
  have e : N^2 ≤ 9*N := by nlinarith [show 0 ≤ N by omega]
  rcases cap with cap|⟨more,fc⟩
  · by_contra! h
    nlinarith only [a,c,e,cap,show (f:ℤ)+1 ≤ 3*N+S by omega]
  have small : N ≤ 6 := by
    by_contra! h
    nlinarith only [a,c,low,more,mul_nonneg (show 0 ≤ 9-N by omega) (show 0 ≤ N-7 by omega)]
  by_contra! bad
  have g : 12 ≤ 3*N+S := by omega
  nlinarith only [a,c,g,more,mul_nonneg (show 0 ≤ 6-N by omega) (show 0 ≤ N-3 by omega)]

theorem budget {lo : ℤ} {f : ℕ}
    (sy : Aᵀ=A) (pd : A.PosDef) (n : Narrow A) (pw : 0 < W)
    (inv : A*U = W • (1 : Sq 27))
    (trusted : 26105 ≤ lo) (cap : (29000-lo)*2268 ≤ 972000+288000*((f:ℤ)+1) ∨ 26941 ≤ lo ∧ 11 ≤ f)
    (z : Vec 27)
    (big : lo*W < 1000*schurE U W (fun i => 1+4*z i)) :
    (∑ i, toll (z i)) ≤ f := by
  have h := lower sy pd n pw inv (fun i => 1+4*z i)
  rw [profile_eval z] at h
  rw [schurE] at big
  simp only [toll,mul_assoc,← sq,Finset.sum_add_distrib,← Finset.mul_sum]
  apply scalar trusted cap (sum_cost z).1 (sum_cost z).2 (cs z)
  apply lt_of_mul_lt_mul_left _ pw.le
  nlinarith only [h,big]

#print axioms budget
end Global29.Schur
