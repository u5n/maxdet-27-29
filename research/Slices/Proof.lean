import Slices.Core
import Order29.Rectangles

/-!
# Interpreting a bit-sliced certificate

Each bit position in a checked packet gives an ordinary modular row
certificate. The interpretation below proves this for arbitrary packets
and arbitrary widths. In particular there is no assumption that the
machine which proposed the packets computed a row basis correctly.
-/
namespace Slices
open Exact Exact.Fibre Matrix
abbrev I := Fin 29

def bit (x k : ℕ) : ℤ := if x.testBit k then 1 else 0

theorem bit_zero (k : ℕ) : bit 0 k = 0 := by simp [bit]

theorem bit_and (x y k : ℕ) : bit (x &&& y) k = bit x k * bit y k := by
  simp only [bit,Nat.testBit_and]
  cases x.testBit k <;> cases y.testBit k <;> decide

theorem bit_xor (x y k : ℕ) : 2 ∣ bit x k + bit y k - bit (x ^^^ y) k := by
  simp only [bit,Nat.testBit_xor]
  cases x.testBit k <;> cases y.testBit k <;> decide

theorem parity (g : ℕ → ℕ) (n k : ℕ) :
    2 ∣ (∑ i ∈ Finset.range n, bit (g i) k) - bit (xorSum g n) k := by
  induction n with
  | zero => simp [xorSum,bit_zero]
  | succ n ih =>
      rw [xorSum,Finset.sum_range_succ]
      have := bit_xor (xorSum g n) (g n) k
      omega

theorem every_iff {n : ℕ} {p : ℕ → Bool} :
    every n p = true ↔ ∀ i < n, p i = true := by
  simp [every]

theorem lower_sym (t : Table) (i j : ℕ) : lower t i j = lower t j i := by
  unfold lower
  split_ifs <;> first | rfl | omega

namespace Slice

def coef (a : Slice) (k i j : ℕ) : ℤ :=
  if i < a.m ∧ j < a.m then
    bit (lower a.p i j) k + 2 * bit (lower a.q i j) k - 4 * bit (lower a.r i j) k
  else 0

def A (a : Slice) (k : ℕ) : Sq 29 := Matrix.of fun i j => a.coef k i j

def G (a : Slice) (k : ℕ) : Sq 29 := Matrix.of fun i j =>
  (if i=j then 28 else 0) + (1+4*a.A k i j)

def Z (a : Slice) (k : ℕ) (i u : I) : ℤ := bit (read a.z i u) k

variable {a : Slice} {k : ℕ} {i j : I}

theorem sym (a : Slice) (k i j : ℕ) : a.coef k i j = a.coef k j i := by
  rw [coef,coef,lower_sym _ i j,lower_sym _ i j,lower_sym _ i j]
  simp only [and_comm]

theorem dec (a : Slice) (k : ℕ) (i j : I) :
    shift (a.G k) 28 i j = 1 + 4*a.A k i j := by
  simp only [shift,G,of_apply]
  omega

theorem iso (a : Slice) (k : ℕ) (hi : a.m ≤ i.val) :
    Isolated (a.G k) 28 1 i := by
  intro b
  rw [dec]
  simp [A,coef,not_lt.mpr hi]

theorem twins (a : Slice) (k : ℕ) (hm : a.m < 29) :
    Class (a.G k) 28 (Finset.Ici ⟨a.m,hm⟩) := by
  apply class_of_columns (a:=1)
  intro i hi j
  have t : a.m ≤ i.val := (show (⟨a.m,hm⟩ : I) ≤ i from Finset.mem_Ici.mp hi)
  rw [dec]
  simp [A,coef,not_lt.mpr t]

structure Valid (a : Slice) : Prop where
  pos : 0 < a.f
  le : a.f ≤ a.m
  small : a.m < 29
  size : (a.w = 0 ∧ 28 < (a.f-1)*(29-a.m)) ∨
    ((a.w = 1 ∨ a.w = 3 ∨ a.w = 5) ∧ 29 + (a.f-1)*a.w < a.f*(29-a.m))
  close : a.w = 0 ∨ ∀ i < a.f, ∀ j < i, a.close i j = true
  cert : ∀ i < a.f, ∀ j < a.m, a.cert i j = true

theorem valid (h : a.ok = true) : Valid a := by
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,every_iff,
    parameters,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.1,h.1.1.2.2.2,h.1.2,h.2⟩

private theorem parity_bit (x y z : Bool) (hk : k < a.width) :
    2 ∣ bit (if x ^^ ((!y) && z) then 2^a.width - 1 else 0) k -
      ((if x then 1 else 0) + if y then 0 else if z then -1 else 0) := by
  cases x <;> cases y <;> cases z <;>
    simp [bit,Nat.testBit_two_pow_sub_one,hk]

theorem Valid.indicator (h : Valid a) (hk : k < a.width)
    (hi : i.val < a.f) (hj : j.val < a.m) :
    2 ∣ bit (xorSum (fun u => read a.z i u &&& lower a.p u j) a.m) k -
      (unit i 1 j + if a.w = 0 then 0 else unit 0 (-1) j) := by
  have c := h.cert _ hi _ hj
  rw [Slice.cert,beq_iff_eq] at c
  rw [c]
  have x : (i.val == j.val) = true ↔ j = i := by
    rw [beq_iff_eq,eq_comm];exact Fin.ext_iff.symm
  have z : (j.val == 0) = true ↔ j = 0 := by
    rw [beq_iff_eq];exact ⟨fun u => Fin.ext u,fun u => by rw [u];rfl⟩
  have y : (a.w == 0) = true ↔ a.w = 0 := beq_iff_eq
  have b := parity_bit (i.val == j.val) (a.w == 0) (j.val == 0) hk
  simp only [x,y,z,unit,target,bne_eq] at b ⊢
  exact b

theorem Valid.column (h : Valid a) (hi : i.val < a.f) (j : I) (hk : k < a.width) :
    2 ∣ (∑ u, a.Z k i u * a.A k u j) -
      (unit i 1 j + if a.w = 0 then 0 else unit 0 (-1) j) := by
  by_cases hj : j.val < a.m
  · let g (u : ℕ) := read a.z i u &&& lower a.p u j
    let term (u : ℕ) := bit (read a.z i u) k * a.coef k u j
    have e : (∑ u, a.Z k i u * a.A k u j) = ∑ u ∈ Finset.range a.m, term u := by
      change (∑ u : I, term u.val) = _
      rw [Fin.sum_univ_eq_sum_range,← Finset.sum_range_add_sum_Ico term h.small.le]
      rw [Finset.sum_eq_zero (s:=Finset.Ico a.m 29) (fun u hu => by
        simp [term,coef,not_lt.mpr (Finset.mem_Ico.mp hu).1]),add_zero]
    have correction : 2 ∣ ∑ u ∈ Finset.range a.m, (term u - bit (g u) k) := by
      apply Finset.dvd_sum
      intro u hu
      simp only [term,coef,Finset.mem_range.mp hu,hj,and_self,↓reduceIte,g,bit_and]
      exact ⟨bit (read a.z i u) k *
        (bit (lower a.q u j) k - 2 * bit (lower a.r u j) k),by ring⟩
    rw [Finset.sum_sub_distrib] at correction
    rw [e]
    have p := parity g a.m k
    have t := h.indicator hk hi hj
    unfold g at p correction
    omega
  have ne : j ≠ i := by intro e;subst j;exact hj (hi.trans_le h.le)
  have nz : j ≠ 0 := by intro e;subst j;exact hj (h.pos.trans_le h.le)
  simp [A,coef,hj,unit,ne,nz]

theorem Valid.forced (h : Valid a) (hk : k < a.width) (w : a.w = 0)
    (hi : i.val < a.f) : Forced (shift (a.G k) 28) i := by
  have c : RowCert (a.A k) 2 (a.Z k i) (unit i 1) := by
    intro j
    simpa [w] using h.column hi j hk
  exact (a.iso k (i:=⟨a.m,h.small⟩) (le_refl _)).force
    (by decide) (by decide : (4:ℤ) ≠ 0) (a.dec k) (c.force (by decide))

theorem Valid.linked (h : Valid a) (hk : k < a.width) (w : a.w ≠ 0)
    (hi : i.val < a.f) : Linked (shift (a.G k) 28) i 0 := by
  have c : RowCert (a.A k) 2 (a.Z k i) (unit i 1 + unit 0 (-1)) := by
    intro j
    simpa [w] using h.column hi j hk
  exact (a.iso k (i:=⟨a.m,h.small⟩) (le_refl _)).link
    (by decide) (by decide : (4:ℤ) ≠ 0) (a.dec k) (c.link (by decide) (by decide))

end Slice
end Slices
