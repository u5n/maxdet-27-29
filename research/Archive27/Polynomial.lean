import Archive27.Pack
import Mathlib.Data.Int.ModEq

/-!
# Integer quadratic scores and modular packing

Each interval variable x encodes a signed sum 2x-ℓ.  Replacing the
coefficients of a quadratic by nonnegative residues computes the required
values modulo m.  Only one direction of the modular filter is needed.
-/

namespace Archive27

open Finset

theorem total_fin (f : ZV) (n : ℕ) : total f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, sum_range_succ]

theorem each_iff (f : ℕ → Bool) (n : ℕ) :
    each f n = true ↔ ∀ i : Fin n, f i = true := by
  induction n with
  | zero => simp [each]
  | succ n ih =>
    rw [each,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,g⟩ ⟨i,hi⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
      · exact e.symm ▸ g
      · exact h ⟨i,lt⟩
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last n)⟩

private theorem sumModEq {α : Type} {f g : α → ℤ} {m : ℤ} (t : Finset α)
    (h : ∀ i, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ t, f i ≡ ∑ i ∈ t, g i [ZMOD m] := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | @insert a t ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a).add ih

theorem residue_mod {m : ℕ} (hm : 0 < m) (a : ℤ) :
    (residue m a : ℤ) ≡ a [ZMOD (m : ℤ)] := by
  have h : 0 < (m : ℤ) := by omega
  rw [residue, Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')]
  exact Int.mod_modEq .. 

theorem residue_le {m : ℕ} (hm : 0 < m) (a : ℤ) :
    residue m a ≤ m := by
  have h : 0 < (m : ℤ) := by omega
  have := Int.emod_lt_of_pos a h
  unfold residue
  omega

def energy {n : ℕ} (A : ZM) (v : Fin n → ℤ) :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * v i * v j

def signedSum {s : Shape} (ℓ : ZV) (x : Point s) (i : Fin s.length) : ℤ :=
  2 * (x i : ℤ) - ℓ i

theorem expand {s : Shape} (A : ZM) (ℓ : ZV) (x : Point s) (z : ℤ) :
    energy A (signedSum ℓ x) - z =
    (∑ i : Fin s.length, ∑ j : Fin s.length, 4 * A i j * (x i : ℤ) * x j) +
    (∑ i : Fin s.length,
      (-2 * total (fun j => (A i j + A j i) * ℓ j) s.length) * (x i : ℤ)) +
    (total (fun i => total (fun j => A i j * ℓ i * ℓ j) s.length) s.length - z) := by
  simp only [energy,signedSum,total_fin,Finset.mul_sum,Finset.sum_mul]
  have switch :
      (∑ i : Fin s.length, ∑ j : Fin s.length, -2 * (A j i * ℓ j) * (x i : ℤ)) =
      (∑ i : Fin s.length, ∑ j : Fin s.length, -2 * (A i j * ℓ i) * (x j : ℤ)) :=
    Finset.sum_comm
  simp only [add_mul,mul_add,Finset.sum_add_distrib,switch]
  rw [← add_sub_assoc,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem polynomial_lane {w m : ℕ} {s : Shape} {x : Point s}
    (hw : 0 < w) (hs : s.sum ≤ 27) (hx : Box s x) (hm : 0 < m)
    (hwidth : m * 1024 ≤ 2^w) (ℓ : ZV) (A : ZM) (z : ℤ) :
    (lane w (polynomial w s ℓ m A z) (place s x) : ℤ) ≡
      energy A (signedSum ℓ x) - z [ZMOD (m : ℤ)] := by
  unfold polynomial
  rw [packQ_plot hw, lane_plot (fun _ h => score_bound hs h
    (fun _ _ => residue_le hm _) (fun _ => residue_le hm _) (residue_le hm _) hm hwidth) hx,
    expand]
  simp only [quad,lin,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  apply Int.ModEq.add _ (residue_mod hm _)
  apply Int.ModEq.add
  · apply sumModEq
    intro i
    apply sumModEq
    intro j
    exact ((residue_mod hm _).mul_right _).mul_right _
  · apply sumModEq
    intro i
    exact (residue_mod hm _).mul_right _

end Archive27
