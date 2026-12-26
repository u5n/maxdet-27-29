import Panel25.Coordinates

/-!
# Integral cuts on a single parity class

For integers of a fixed parity each secant between successive allowed
squares is a global affine lower bound. We apply different secants on
the two parts of the panel identified by the first large row.
-/

namespace Panel25.Box
open Exact Matrix Panel26
variable {T U : SetN 29} {v : Row} {a e d u m : ℤ}

structure Costs (T : SetN 29) (v : Row) (a e : ℤ) : Prop where
  size : T.card = 25
  total : ∑ i ∈ T, v i * v i = e
  parity : ∀ i ∈ T, v i % 2 = a % 2

private theorem cutBound {t b : ℤ} (h : t%2 = b%2) :
    (2*b+2)*t - b*(b+2) ≤ t*t := by
  have k : t ≤ b ∨ b+2 ≤ t := by omega
  have f : 0 ≤ (t-b)*(t-b-2) := by
    rcases k with k|k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  linarith only [f]

theorem Costs.sec (h : Costs T v a e) (sub : U ⊆ T) (b : ℤ) (hb : a%2 = b%2) :
    (2*b+2) * (∑ i ∈ U, v i) - U.card * (b*(b+2)) ≤ ∑ i ∈ U, v i * v i := by
  have k := Finset.sum_le_sum (s:=U) fun i hi => cutBound ((h.parity i (sub hi)).trans hb)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at k
  rw [← Finset.mul_sum] at k
  exact k

theorem Costs.low (h : Costs T v a e) : 25*(a%2) ≤ e := by
  by_cases p : a % 2 = 0
  · rw [p,mul_zero,← h.total]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have t := h.sec (U:=T) (by exact fun _ ha => ha) (-1) (by omega)
  rw [h.size,h.total] at t
  norm_num at t
  omega

theorem Costs.global (h : Costs T v a e) (hd : d ≤ 28 + 2 * ∑ i ∈ T, v i) :
    d ≤ global (a%2) e := by
  have t (b : ℤ) (hb : a%2 = b%2) := h.sec (U:=T) (fun _ ha => ha) b hb
  unfold Box.global
  split
  · have u := t 0 (by omega)
    have w := t 2 (by omega)
    rw [h.size,h.total] at u w
    norm_num at u w
    omega
  have u := t 1 (by omega)
  have w := t 3 (by omega)
  rw [h.size,h.total] at u w
  norm_num at u w
  omega

theorem Costs.signs (h : Costs T v a e) (he : e = 25) :
    ∀ i ∈ T, PM (v i) := by
  have odd : a % 2 = 1 := by
    by_contra g
    have even : 2 ∣ ∑ i ∈ T, v i * v i := by
      apply Finset.dvd_sum
      intro i hi
      have := h.parity i hi
      exact dvd_mul_of_dvd_left (by omega) _
    rw [h.total,he] at even
    omega
  have nn (i) (hi : i ∈ T) : 0 ≤ v i * v i - 1 := by
    have n : v i ≠ 0 := by have := h.parity i hi; omega
    have k := mul_self_pos.mpr n
    omega
  have sum : ∑ i ∈ T, (v i * v i - 1) = 0 := by
    simp [Finset.sum_sub_distrib,h.total,he,h.size]
  intro i hi
  have b := (Finset.sum_eq_zero_iff_of_nonneg nn).mp sum i hi
  rw [sub_eq_zero,← sq,sq_eq_one_iff] at b
  exact b

private theorem bounded (h : ∀ i ∈ U, PM (v i)) :
    -(U.card:ℤ) ≤ ∑ i ∈ U, v i ∧ ∑ i ∈ U, v i ≤ (U.card:ℤ) := by
  have a := Finset.sum_le_sum (s:=U) (f:=fun _ => (-1:ℤ)) (g:=v) fun i hi => by
    rcases h i hi with t|t <;> omega
  have b := Finset.sum_le_sum (s:=U) (f:=v) (g:=fun _ => (1:ℤ)) fun i hi => by
    rcases h i hi with t|t <;> omega
  simpa using And.intro a b

theorem Costs.localCut (h : Costs T v a e) (sub : U ⊆ T) (size : (U.card:ℤ) = m)
    (hd : d ≤ 28 + 2 * ∑ i ∈ T, v i)
    (hu : u = (∑ i ∈ T, v i) - 2 * ∑ i ∈ U, v i) :
    d ≤ localCap m (a%2) e u := by
  have card : ((T \ U).card:ℤ) = 25-m := by
    rw [Finset.card_sdiff_of_subset sub,h.size]
    have t := Finset.card_le_card sub
    rw [h.size] at t
    omega
  have rest : T \ U ⊆ T := Finset.sdiff_subset
  have sum := Finset.sum_sdiff sub (f:=v)
  have sqs := Finset.sum_sdiff sub (f:=fun i => v i * v i)
  rw [h.total] at sqs
  unfold localCap
  split
  · rename_i he
    have lo := bounded (U:=U) fun i hi => h.signs he i (sub hi)
    have hi := bounded (U:=T \ U) fun i hi => h.signs he i (rest hi)
    have upper : u ≤ 25 := by linarith only [lo.1,hi.2,card,size,hu,sum]
    have lower : -25 ≤ u := by linarith only [lo.2,hi.1,card,size,hu,sum]
    have ab : u.natAbs ≤ 25 := by clear hu; omega
    rw [ite_eq_left ab]
    have b : (∑ i ∈ U, v i) ≤ min m (25-m-u) :=
      le_min (by linarith only [lo.2,size]) (by linarith only [hi.2,card,hu,sum])
    linarith only [hd,hu,b]
  split
  · have l := h.sec sub 4 (by omega)
    have r := h.sec rest 0 (by omega)
    rw [size] at l
    rw [card] at r
    norm_num at l r
    have k : 12 * ∑ i ∈ U, v i ≤ e + 24*m - 2*u := by
      linarith only [sqs,sum,hu,l,r]
    omega
  have l := h.sec sub 3 (by omega)
  have r := h.sec rest 1 (by omega)
  rw [size] at l
  rw [card] at r
  norm_num at l r
  have k : 12 * ∑ i ∈ U, v i ≤ e + 12*m + 75 - 4*u := by
    linarith only [sqs,sum,hu,l,r]
  omega

end Panel25.Box
