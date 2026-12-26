import Global29.Trial

/-!
# A panel and the complementary block

In the exposed principal block R, let F have all its off-diagonal
entries equal to 1, also against M = R ∖ F. Write a = 28 + |F|.
The Schur complement on M is G[M] − (|F|/a)J.
We retain its absolute mass. The signs used in the trial vector
extract a lower bound on the price even before any new digit is known.
-/
namespace Global29
open Exact Matrix Flat

variable {G X : Sq 29} {R F M : FSet} {j : I} {d : ℕ}

def blockCost (G : Sq 29) (M : FSet) (f : ℤ) :=
  ∑ i ∈ M, ∑ k ∈ M, |(28+f)*G i k-f|

def slack (f s : ℤ) := max 0 (min (28+f-s) (3*(28+f)+s))

def side (G : Sq 29) (j : I) (f s : ℤ) : ZVec :=
  fun i => if (28+f)*G j i-s < 0 then -1 else 1

theorem signed_side (G : Sq 29) (j : I) (f s : ℤ) (i : I) :
    PM (side G j f s i) := by
  unfold side
  split <;> simp [PM]

theorem side_value (c : Candidate G d) (M : FSet) (j : I) {f s : ℤ} (hf : 0 ≤ f) :
    M.card*slack f s ≤ (28+f)*lin G M j (side G j f s) -
      s*(∑ i ∈ M,side G j f s i) := by
  have entry (i : I) : slack f s ≤ (28+f)*(side G j f s i*G j i)-s*side G j f s i := by
    have a := c.residue j i
    have h : G j i ≤ -3 ∨ 1 ≤ G j i := by omega
    have abs : slack f s ≤ |(28+f)*G j i-s| := by
      apply max_le (abs_nonneg _)
      rcases h with h|h
      · apply (min_le_right _ _).trans
        apply le_trans _ (neg_le_abs _)
        nlinarith only [mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 28+f by omega)]
      apply (min_le_left _ _).trans
      apply le_trans _ (le_abs_self _)
      nlinarith only [mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 28+f by omega)]
    unfold side
    split
    next h =>
      rw [abs_of_neg h] at abs
      linarith only [abs]
    next h =>
      rw [abs_of_nonneg (not_lt.mp h)] at abs
      linarith only [abs]
  have x := Finset.sum_le_sum (s:=M) (fun i _ => entry i)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum] at x
  exact x

theorem side_form (G : Sq 29) (M : FSet) (f : ℤ) {z : ZVec}
    (pm : ∀ i, PM (z i)) :
    (28+f)*form G M z - f*(∑ i ∈ M,z i)^2 ≤ blockCost G M f := by
  have x : (∑ i ∈ M,z i)^2 = ∑ i ∈ M, ∑ k ∈ M, z i*z k := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [x,form,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [show (28+f)*(z i*G i k*z k)-f*(z i*z k) = (z i*z k)*((28+f)*G i k-f) by ring]
  rcases pm_mul (pm i) (pm k) with h|h
  · rw [h,one_mul];exact le_abs_self _
  rw [h,neg_one_mul];exact neg_le_abs _

def blockVec (G : Sq 29) (F : FSet) (j : I) (z : ZVec) (b q h : ℤ) : ZVec :=
  let f := (F.card:ℤ)
  let s := weight G F j
  fun i => if i ∈ F then (28+f)*b*G j i - (b*s+28*q*h) else 28*(28+f)*q*z i

set_option maxHeartbeats 1600000 in
theorem block_value (c : Candidate G d)
    (sub : F ⊆ R) (rem : M = R \ F)
    (pl : Plain G F 1) (flat : ∀ i ∈ F, ∀ k ∈ M, G i k = 1)
    (j : I) (z : ZVec) (b q : ℤ) :
    let f := (F.card:ℤ)
    let a := 28+f
    let h := ∑ i ∈ M, z i
    let s := weight G F j
    let v := energy G F j
    let x := blockVec G F j z b q h
    2*(28*a*b)*lin G R j x - form G R x =
      28*a*b^2*(a*v-s^2) + 28^2*a*(2*b*q*(a*lin G M j z-s*h)-q^2*(a*form G M z-f*h^2)) := by
  intro f a h s v x
  let p := b*s+28*q*h
  let l := 28*a*q
  have mf (i : I) (hi : i ∈ F) : x i = a*b*G j i-p := by
    unfold x blockVec
    simp only [hi,↓reduceIte]
    rfl
  have mm (i : I) (hi : i ∈ M) : x i = l*z i := by
    have n : i ∉ F := (Finset.mem_sdiff.mp (show i ∈ R \ F from rem ▸ hi)).2
    unfold x blockVec
    simp only [n,↓reduceIte]
    rfl
  have sf : ∑ i ∈ F, x i = a*b*s-f*p := by
    rw [Finset.sum_congr rfl mf,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul]
    rfl
  have sm : ∑ i ∈ M, x i = l*h := by
    rw [Finset.sum_congr rfl mm,← Finset.mul_sum]
  have e (i : I) (hi : i ∈ F) : x i^2 =
      (a*b)^2 * G j i^2 - 2*(a*b)*p*G j i + p^2 := by
    rw [mf i hi];ring
  have es : ∑ i ∈ F, x i^2 = (a*b)^2*v - 2*(a*b)*p*s+f*p^2 := by
    rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    rfl
  have fm : form G M x = l^2*form G M z := by
    rw [form,form,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mm i hi,mm k hk]
    ring
  have lf (i : I) (hi : i ∈ F) : x i * G j i = a*b*G j i^2 - p*G j i := by
    rw [mf i hi];ring
  have lm (i : I) (hi : i ∈ M) : x i * G j i = l*(z i*G j i) := by
    rw [mm i hi,mul_assoc]
  have val : lin G R j x = l*lin G M j z + (a*b*v-p*s) := by
    have u := Finset.sum_sdiff (f:=fun i => x i*G j i) sub
    rw [← rem] at u
    rw [lin,← u,Finset.sum_congr rfl lf,Finset.sum_congr rfl lm,
      Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    rfl
  rw [form_union c.sym sub rem flat,form_flat c pl,sf,sm,es,fm,val]
  unfold l p a
  ring

theorem block_bound (c : Candidate (gram X) d)
    (sub : F ⊆ R) (rem : M = R \ F)
    (pl : Plain (gram X) F 1) (flat : ∀ i ∈ F, ∀ k ∈ M, gram X i k = 1)
    (miss : j ∉ R) {b : ℤ} (bp : 0 < b)
    (bc : blockCost (gram X) M F.card ≤ b) :
    let G := gram X
    let f := (F.card:ℤ)
    let s := weight G F j
    let v := energy G F j
    let q := (M.card:ℤ)*slack f s
    (((28+f)*v-s^2)*b+28*q^2)*vol G R ≤ 28*(28+f)*b*(29*vol G R-vol G (insert j R)) := by
  intro G f s v q
  let z := side G j f s
  let h := ∑ i ∈ M,z i
  have t := trial c miss (blockVec G F j z b q h) (28*(28+f)*b)
  rw [block_value c sub rem pl flat j z b q] at t
  have fp : 0 ≤ f := Int.natCast_nonneg _
  have qp : 0 ≤ q := mul_nonneg (Int.natCast_nonneg _) (le_max_left _ _)
  have l : q ≤ (28+f)*lin G M j z-s*h := side_value c M j fp
  have r : (28+f)*form G M z-f*h^2 ≤ b := (side_form G M f (signed_side G j f s)).trans bc
  have combined : b*q^2 ≤ 2*b*q*((28+f)*lin G M j z-s*h)-q^2*((28+f)*form G M z-f*h^2) := by
    linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ 2*b*q by positivity),
      mul_le_mul_of_nonneg_left r (sq_nonneg q)]
  let a := 28+f
  have ap : 0 < a := by unfold a;omega
  change (28*a*b^2*(a*v-s^2)+28^2*a*(2*b*q*(a*lin G M j z-s*h)-
    q^2*(a*form G M z-f*h^2)))*vol G R ≤ (28*a*b)^2*(29*vol G R-vol G (insert j R)) at t
  apply le_of_mul_le_mul_left _ (show 0 < 28*a*b by positivity)
  change 28*a*b*(((a*v-s^2)*b+28*q^2)*vol G R) ≤ 28*a*b*(28*a*b*(29*vol G R-vol G (insert j R)))
  change b*q^2 ≤ 2*b*q*(a*lin G M j z-s*h)-q^2*(a*form G M z-f*h^2) at combined
  linarith only [t,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left combined (show 0 ≤ 28^2*a by positivity))
    (show 0 ≤ vol G R from (vol_pos c.pd R).le)]

#check block_bound
#print axioms block_bound
end Global29
