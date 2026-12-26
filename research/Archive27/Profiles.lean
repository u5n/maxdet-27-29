import Archive27.Polynomial
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Elimination by the second moment of the class sums

The Gram constraint supplies the value of the sum of every quadratic over
the columns.  A contradiction follows if there are no allowed columns,
if each value is divisible by 31 but their sum is not, or if all values
are nonnegative but the required sum is negative.
-/

namespace Archive27.Row

open Finset

structure Valid (a : Row) : Prop where
  tpos : 0 < a.t
  wide : 15 ≤ a.w
  spare : a.r + 10 ≤ a.w
  small : a.shape.sum ≤ 27
  counts : a.groupsOK = true
  inverse : a.inverseOK = true
  dual : a.dualOK = true

theorem valid {a : Row} (h : a.ok = true) : Valid a := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hp,hw⟩,hr⟩,hs⟩,hg⟩,hi⟩,hd⟩ := h
  exact ⟨hp,hw,hr,hs,hg,hi,hd⟩

variable {a : Row}

def first (a : Row) : Fin a.m := ⟨0,Nat.succ_pos _⟩

theorem size_first (a : Row) : a.size a.first = 1 := by
  simp [size,first]

theorem size_succ (a : Row) (i : Fin a.rest.length) :
    a.size i.succ = (a.rest[i] : ℤ) := by
  simp [size,Fin.val_succ,List.getD_eq_getElem?_getD]

theorem make_box (k : Fin a.m → ℕ) (hk : ∀ i, (k i : ℤ) ≤ a.size i)
    (hzero : k a.first = 0) : Box a.shape k := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Nat.le_of_eq hzero
  · have t := hk j.succ
    rw [size_succ] at t
    exact Int.ofNat_le.mp t

theorem energy_neg {n : ℕ} (A : ZM) (v : Fin n → ℤ) :
    energy A (fun i => -v i) = energy A v := by simp [energy]

def Profile (a : Row) (v : Fin a.m → ℤ) : Prop :=
  ∀ i : Fin a.m, ∃ p : ℕ, (p : ℤ) ≤ a.size i ∧ v i = 2 * (p : ℤ) - a.size i

theorem Profile.reflect {v : Fin a.m → ℤ} (hp : a.Profile v) :
    ∃ x : Point a.shape, Box a.shape x ∧
      ∀ A : ZM, energy A (signedSum a.size x) = energy A v := by
  choose k hk hv using hp
  by_cases h : k a.first = 0
  · refine ⟨k,make_box k hk h,fun A => ?_⟩
    exact congrArg (energy A) (funext (fun i => (hv i).symm))
  · let x (i : Fin a.m) := (a.size i - (k i : ℤ)).toNat
    have ex (i : Fin a.m) : (x i : ℤ) = a.size i - (k i : ℤ) :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hk i))
    have hx (i : Fin a.m) : (x i : ℤ) ≤ a.size i := by rw [ex];omega
    have hzero : x a.first = 0 := by
      have eq := ex a.first
      rw [size_first] at eq
      omega
    refine ⟨x,make_box x hx hzero,fun A => ?_⟩
    rw [← energy_neg A v]
    refine congrArg (energy A) (funext (fun i : Fin a.m => ?_))
    unfold signedSum
    rw [hv,ex]
    ring

theorem Profile.bound {v : Fin a.m → ℤ} (hp : a.Profile v) :
    |energy a.D v| ≤ a.magnitude := by
  have hv (i : Fin a.m) : |v i| ≤ a.size i := by
    obtain ⟨p,hp,e⟩ := hp i
    exact abs_le.mpr (by omega)
  unfold energy magnitude
  simp only [total_fin,Int.natCast_natAbs]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply Finset.sum_le_sum
  intro i _
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_mul]
  have hi := le_trans (abs_nonneg _) (hv i)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)) (hv j)
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) hi)

theorem Valid.Q_zero (h : Valid a) {x : Point a.shape} (hx : Box a.shape x)
    (hc : energy a.C (signedSum a.size x) = 3 * (a.t : ℤ)) :
    lane a.w a.Q (place a.shape x) % 2^a.r = 0 := by
  have hw := h.wide
  have hwidth : 2^a.r * 1024 ≤ 2^a.w := by
    rw [show (1024 : ℕ) = 2^10 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) h.spare
  have e := polynomial_lane (by omega) h.small hx (Nat.two_pow_pos _) hwidth
    a.size a.C (3 * (a.t : ℤ))
  rw [hc,sub_self,Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast] at e
  unfold Q
  rw [Nat.shiftLeft_eq,one_mul]
  exact Nat.mod_eq_zero_of_dvd e

theorem Valid.keep_lane_mod (h : Valid a) {x : Point a.shape} (hx : Box a.shape x)
    (hc : energy a.C (signedSum a.size x) = 3 * (a.t : ℤ)) {p : ℕ}
    (hp : 0 < p) (hwp : p * 1024 ≤ 2^a.w) :
    (lane a.w (a.keepP p) (place a.shape x) : ℤ) ≡
      energy a.D (signedSum a.size x) [ZMOD (p : ℤ)] := by
  have hr := h.spare
  unfold keepP
  rw [keep_lane (by omega) (place_lt hx) (h.Q_zero hx hc)]
  simpa only [sub_zero] using polynomial_lane (by omega) h.small hx hp hwp a.size a.D 0

theorem Valid.impossible (h : Valid a) (v : Fin 27 → Fin a.m → ℤ)
    (hp : ∀ j, a.Profile (v j)) (hc : ∀ j, energy a.C (v j) = 3 * (a.t : ℤ))
    (hd : ∑ j, energy a.D (v j) = a.target) : False := by
  have hs (j : Fin 27) :
      ∃ x : Point a.shape, Box a.shape x ∧
      energy a.C (signedSum a.size x) = 3 * (a.t : ℤ) ∧
      energy a.D (signedSum a.size x) = energy a.D (v j) := by
    obtain ⟨x,hx,e⟩ := (hp j).reflect
    exact ⟨x,hx,(e a.C).trans (hc j),e a.D⟩
  have test := h.dual
  have hw := h.wide
  have hr := h.spare
  unfold dualOK at test
  split at test
  · obtain ⟨x,hx,hq,_⟩ := hs 0
    have nz := nonzero_zero (by omega) (place_lt hx) (h.Q_zero hx hq)
    rw [of_decide_eq_true test,lane_ones (by omega) (place_lt hx)] at nz
    contradiction
  split at test
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    have hwp : 31 * 1024 ≤ 2^a.w :=
      le_trans (show 31 * 1024 ≤ 2^15 by decide) (Nat.pow_le_pow_right (by decide) hw)
    have dvd : 31 ∣ a.target := by
      rw [← hd]
      apply Finset.dvd_sum
      intro j _
      obtain ⟨x,hx,hq,he⟩ := hs j
      have g := h.keep_lane_mod hx hq (by decide) hwp
      rw [← he]
      apply g.dvd_iff.mp
      exact Int.natCast_dvd_natCast.mpr (multiple31_lane (by omega) (place_lt hx) test.2)
    exact test.1 (Int.emod_eq_zero_of_dvd dvd)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨wide,neg⟩,bound⟩,mask⟩ := test
    have hwp : 32768 * 1024 ≤ 2^a.w :=
      le_trans (show 32768 * 1024 ≤ 2^25 by decide) (Nat.pow_le_pow_right (by decide) wide)
    apply (not_lt_of_ge _ neg)
    rw [← hd]
    apply Finset.sum_nonneg
    intro j _
    obtain ⟨x,hx,hq,he⟩ := hs j
    have eq := (h.keep_lane_mod hx hq (by decide) hwp).eq
    rw [he,← Int.natCast_emod] at eq
    have small : lane a.w (a.keepP 32768) (place a.shape x) % 32768 < 16384 :=
      below_lane (show 14 < a.w by omega) (place_lt hx) mask
    have b := (abs_le.mp (le_trans (hp j).bound bound)).1
    omega

end Archive27.Row
