import Global29.Kernel
import Global29.Scores
import Global29.Block
import Upper29.Algebra

/-!
# From unknown digits to a checked affine inequality

If their price is k and the sum of squared digits on F is q,
the sum of the digits is 2k−3q. This fixes both the first and the
second moment of the Gram entries on F. The checker needs only
⌈k/2⌉ ≤ q ≤ k. Large prices are ruled out by Cauchy's inequality.
-/
namespace Global29
open Exact Matrix Flat

variable {X G : Sq 29} {R F M : FSet} {j : I} {d : ℕ}
    {a : Rates} {b D E T : ℤ} {p f g m : ℕ}

theorem profile (c : Candidate G d) (F : FSet) (j : I) :
    ∃ k q : ℕ, expense G F j = k ∧ q ≤ k ∧ k ≤ 2*q ∧
      weight G F j = (F.card:ℤ) + 8*k - 12*q ∧
      energy G F j = (F.card:ℤ) + 16*k - 8*q := by
  let z := fun i => digit (G i j)
  let x := ∑ i ∈ F, z i^2
  let y := ∑ i ∈ F, z i
  let L := expense G F j
  have xpos : 0 ≤ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have lpos : 0 ≤ L := Finset.sum_nonneg fun _ _ => pay_nonneg _
  have lower : -y ≤ x := by
    rw [show y = ∑ i ∈ F, z i from rfl,← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun _ _ => (cheap _).1
  have upper : y ≤ x := Finset.sum_le_sum fun _ _ => (cheap _).2
  have rel : 2*L = 3*x+y := by
    unfold L expense x y
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => pay_eq _
  refine ⟨L.toNat,x.toNat,by omega,by omega,by omega,?_⟩
  have e (i : I) (_ : i ∈ F) : G j i = 1+4*z i :=
    (sym c i j).trans (digit_eq c i j)
  have w : weight G F j = (F.card:ℤ) + 4*y := by
    rw [Flat.weight,Finset.sum_congr rfl e,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum]
  have e2 (i : I) (h : i ∈ F) : G j i^2 = 1+8*z i+16*z i^2 := by
    rw [e i h];ring
  have v : energy G F j = (F.card:ℤ) + 8*y + 16*x := by
    rw [energy,Finset.sum_congr rfl e2,Finset.sum_add_distrib,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum,← Finset.mul_sum]
  omega

namespace Rates

structure Valid (a : Rates) (p f g m : ℕ) (b D T : ℤ) : Prop where
  size : 1 < m+p
  bp : 0 < b
  ap : 0 ≤ a.avg
  sp : 0 ≤ a.slope
  avg : D*a.avg^p ≤ scale^p*T
  lo : D*a.lo*a.hi^(p-1) ≤ scale^p*T
  stop : (29*scale-a.lo)*(28+(f:ℤ)) ≤ scale*((f:ℤ)+8*(a.stop:ℤ))
  split : ∀ l ≤ p, (p:ℤ)*(a.hi-a.avg)+(l:ℤ)*a.shift ≤
    a.slope*demand f l ((28*(p-l+1))/(m+p-1) : ℕ)
  charge : ∀ k : ℕ, k < a.stop → a.offer k < a.hi → ∀ q ≤ k, k ≤ 2*q →
    (29*scale-max a.lo (a.offer k))*(28*(28+(f:ℤ))*b) ≤
      scale*Global29.charge f g b k q

theorem verified (check : a.sound p f g m b D T = true) : a.Valid p f g m b D T := by
  simp only [sound,Bool.and_eq_true,decide_eq_true_eq,Upper29.every_iff] at check
  obtain ⟨⟨⟨size,bp,ap,sp,avg,lo,stop⟩,split⟩,charges⟩ := check
  refine ⟨size,bp,ap,sp,avg,lo,stop,fun l le => ?_,fun k lt short q small low => ?_⟩
  · exact of_decide_eq_true (split l (Nat.lt_succ_of_le le))
  have hd := charges k lt
  simp only [test,Bool.or_eq_true,decide_eq_true_eq,Upper29.every_iff] at hd
  exact ((hd.resolve_left (not_le.mpr short)) q (Nat.lt_succ_of_le small)).resolve_left
    (not_lt.mpr low)

end Rates

theorem scale_pos : 0 < scale := by decide

theorem exchange {A B C : ℤ} (ap : 0 < A) (dp : 0 < D)
    (cost : B*D ≤ A*(29*D-E)) (upper : (29*scale-C)*A ≤ scale*B) :
    scale*E ≤ D*C := by
  apply le_of_mul_le_mul_left _ ap
  linarith only [mul_le_mul_of_nonneg_left cost scale_pos.le,mul_le_mul_of_nonneg_right upper dp.le]

theorem offer_bound (c : Candidate (gram X) d)
    (sub : F ⊆ R) (rem : M = R \ F)
    (pl : Plain (gram X) F 1) (flat : ∀ i ∈ F, ∀ k ∈ M, gram X i k = 1)
    (miss : j ∉ R) (bc : blockCost (gram X) M F.card ≤ b)
    (rates : a.Valid p F.card M.card m b (vol (gram X) R) T)
    (low : vol (gram X) R * a.lo < scale * vol (gram X) (insert j R))
    (high : scale * vol (gram X) (insert j R) ≤ vol (gram X) R * a.hi) :
    scale * vol (gram X) (insert j R) ≤
      vol (gram X) R * a.offer (expense (gram X) F j) := by
  obtain ⟨k,q,cost,small,lower,w,v⟩ := profile c F j
  rw [cost]
  by_cases early : a.hi ≤ a.offer k
  · exact high.trans (mul_le_mul_of_nonneg_left early (vol_pos c.pd _).le)
  let f := (F.card:ℤ)
  let g := (M.card:ℤ)
  let y := weight (gram X) F j
  let V := energy (gram X) F j
  let e := vol (gram X) (insert j R)
  let D := vol (gram X) R
  have dp : 0 < D := vol_pos c.pd _
  have bp := rates.bp
  have fp : 0 < 28+f := by unfold f;positivity
  have bound : (((28+f)*V-y^2)*b+28*(g*slack f y)^2)*D ≤
      28*(28+f)*b*(29*D-e) :=
    block_bound c sub rem pl flat miss bp bc
  have below : k < a.stop := by
    by_contra! no
    have cs : y^2 ≤ f*V := Flat.cs _ _ _
    have large : f+8*(a.stop:ℤ) ≤ V := by unfold V f;omega
    have big : (f+8*(a.stop:ℤ))*D ≤ (28+f)*(29*D-e) := by
      apply le_of_mul_le_mul_left _ (show 0 < 28*b by positivity)
      have t : 28*(f+8*(a.stop:ℤ)) ≤ (28+f)*V-y^2 := by linarith only [cs,large]
      have nt : 0 ≤ 28*(g*slack f y)^2 := by positivity
      linarith only [bound,mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right t bp.le) nt) dp.le]
    exact (not_le.mpr low) (exchange fp dp big rates.stop)
  have exactBound : charge f g b k q * D ≤ 28*(28+f)*b*(29*D-e) := by
    unfold y V at bound
    rw [w,v] at bound
    exact bound
  have result := exchange (show 0 < 28*(28+f)*b by positivity) dp exactBound
    (rates.charge k below (not_le.mp early) q small lower)
  rw [mul_max_of_nonneg _ _ dp.le,le_max_iff] at result
  exact result.resolve_left (not_le.mpr low)

#check profile
#check offer_bound
#print axioms offer_bound
end Global29
