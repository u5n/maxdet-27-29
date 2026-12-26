import Order29.Panel.Projector
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# A small column and a distinct anchor

The first pivot has the smallest absolute column sum.  The second pivot
can be chosen with scalar product −1 and a different column sum.  The
rank-two identity then forces an integer square for every other column.
-/
namespace Exact.DoublePanel
open Matrix hiding col
open Exact.Panel (col inner)
variable {X : Sq 29} {T : SetN 29} {i j k l : I}

def Least (X : Sq 29) (T : SetN 29) (j : I) :=
  ∀ k, col X T j ^ 2 ≤ col X T k ^ 2

def Short (a : ℤ) := a = -1 ∨ a = 3 ∨ a = -5 ∨ a = 7

theorem Data.pivot (h : Data X T) : ∃ j, Least X T j ∧ Short (col X T j) := by
  obtain ⟨j,_,best⟩ := Finset.univ.exists_min_image
    (fun k => col X T k ^ 2) (show (Finset.univ : Finset I).Nonempty from ⟨0,by simp⟩)
  have le : Least X T j := fun k => best k (Finset.mem_univ k)
  refine ⟨j,le,?_⟩
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => le k)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h.mass] at e
  have b : -7 ≤ col X T j ∧ col X T j ≤ 7 := by
    norm_num at e
    constructor <;> nlinarith
  have d := h.col_digit j
  unfold Digit at d
  unfold Short
  omega

theorem Data.normal_mass (h : Data X T) (j : I) :
    ∑ k ∈ others j, col X T k ^ 2 = 1485 - col X T j ^ 2 := by
  have e := h.mass
  rw [split_sum _ j] at e
  linarith

theorem Data.normal_first (h : Data X T) (j : I) :
    ∑ k ∈ others j, inner X T j k * col X T k = 28 * col X T j := by
  have e := h.first j
  rw [split_sum _ j,h.diag] at e
  linarith

private theorem potential {t b a e : ℤ} (b1 : Digit t) (p : PM e)
    (low : e*a ≤ 7) (same : t = -1 → b = a) :
    16 * (e * (t*b) + e*a) ≤ b^2 + 90 * (t^2 - 1) := by
  by_cases nt : t = -1
  · rw [same nt,nt]
    nlinarith [sq_nonneg a]
  have cost := b1.exception nt
  rcases p with v|v <;> rw [v] at low ⊢
  · nlinarith only [sq_nonneg (b-8*t),low,cost]
  · nlinarith only [sq_nonneg (b+8*t),low,cost]

theorem Data.anchor (h : Data X T) (short : Short (col X T j)) :
    ∃ k, k ≠ j ∧ inner X T j k = -1 ∧ col X T k ≠ col X T j := by
  by_contra! bad
  by_cases first : col X T j = -1
  · have same (k) : col X T k = -1 := by
      by_cases ne : k=j
      · exact ne.symm ▸ first
      have up := h.ceiling ne
      have plain : inner X T j k = -1 := by
        by_contra np
        have := (h.inner_digit j k).exception np
        rw [first] at up
        linarith only [up,this]
      exact (bad k ne plain).trans first
    have x := h.mass
    norm_num [same] at x
  have sign : ∃ e : ℤ, PM e ∧ e * col X T j ≤ 7 ∧
      1485 - col X T j^2 + 90*(col X T j^2 - 1) < 896 * (e * col X T j) := by
    rcases short with a|a|a|a
    · contradiction
    · exact ⟨1,Or.inl rfl,by rw [a];decide⟩
    · exact ⟨-1,Or.inr rfl,by rw [a];decide⟩
    · exact ⟨1,Or.inl rfl,by rw [a];decide⟩
  obtain ⟨e,p,b,lim⟩ := sign
  have cost (k) (hk : k ∈ others j) := potential
    (h.inner_digit j k) p b (bad k (Finset.mem_erase.mp hk).1)
  have u := Finset.sum_le_sum cost
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,h.normal_first,h.normal_mass,
    h.rest,Finset.sum_const,nsmul_eq_mul,others_card] at u
  norm_num at u
  linarith only [u,lim]

def minor (a b t : ℤ) := 55 + a^2 + b^2 - 55*t^2 + 2*a*b*t

theorem Data.pair (h : Data X T) (ne : k ≠ j) :
    D X T j j * D X T k k - D X T j k ^ 2 =
      55 * minor (col X T j) (col X T k) (inner X T j k) := by
  rw [h.diagonal,h.diagonal,off (Ne.symm ne),minor]
  ring

def Perfect (z : ℤ) := (z.toNat.sqrt:ℤ)^2 = z

instance (z : ℤ) : Decidable (Perfect z) := inferInstanceAs (Decidable ((z.toNat.sqrt:ℤ)^2 = z))

theorem perfect_of_square (p : ℤ) : Perfect (p^2) := by
  have e : (p^2).toNat = p.natAbs * p.natAbs := by
    rw [← Int.natAbs_mul,← sq]
    exact Int.ofNat_injective ((Int.toNat_of_nonneg (sq_nonneg p)).trans (Int.natAbs_of_nonneg (sq_nonneg p)).symm)
  rw [Perfect,e,Nat.sqrt_eq,Int.natCast_natAbs,sq_abs]

theorem Data.square (h : Data X T) (short : Short (col X T j)) (ne : l ≠ j) :
    Perfect (minor (col X T j) (col X T l) (inner X T j l)) := by
  obtain ⟨k,nk,e,b⟩ := h.anchor short
  have u := h.rank j k l
  rw [h.pair nk,h.pair ne,e] at u
  have r : minor (col X T j) (col X T k) (-1) = (col X T k - col X T j)^2 := by
    unfold minor;ring
  rw [r] at u
  let a := 55 * (col X T k - col X T j)
  let w := D X T j j * D X T k l - D X T j k * D X T j l
  let z := minor (col X T j) (col X T l) (inner X T j l)
  have nz : a ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr b)
  have div : w^2 = a^2*z := by
    unfold w a z
    rw [← u]
    ring
  obtain ⟨p,hp⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n:=2) (by decide)).mp
    (show a^2 ∣ w^2 from ⟨z,div⟩)
  rw [hp,mul_pow] at div
  have eq := mul_left_cancel₀ (pow_ne_zero 2 nz) div
  change Perfect z
  rw [← eq]
  exact perfect_of_square p

end Exact.DoublePanel
