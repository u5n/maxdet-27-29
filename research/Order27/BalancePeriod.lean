import Order27.BalanceCert
import Order27.BalanceShape

/-! # Comparing seven balanced parts to each smaller count for all h ≥ 15

For k smaller than seven, split h into congruence classes modulo 7k.
Both balanced shapes are affine in the quotient. On every residue class
their weight difference has positive constant and nonnegative remaining
coefficients after multiplication by the same positive seventh power.
-/
namespace Order27.Balance
open Poly (Line atNat)
variable {h k b : ℕ}

def family (b k s : ℕ) : List Line :=
  let n := 4*b+3
  List.replicate (7-k) (0,0) ++
    (List.replicate (n%k) (n/k+1,s) ++ List.replicate (k-n%k) (n/k,s))

theorem family_length (b s : ℕ) (hk : 0 < k) (le : k ≤ 7) :
    (family b k s).length = 7 := by
  have m := Nat.mod_lt (4*b+3) hk
  simp only [family,List.length_append,List.length_replicate]
  omega

theorem ignore_zero (hh : 0 < h) (s : ℕ) (L : List ℕ) :
    index h (List.replicate s 0 ++ L) = index h L := by
  induction s with
  | zero => rfl
  | succ s ih => rw [List.replicate_succ,List.cons_append,index_zero hh,ih]

theorem family_value (hh : 0 < h) (hk : 0 < k) (s t : ℕ)
    (eq : 4*h+3 = 4*b+3+k*(s*t)) :
    index h ((family b k s).map (atNat t)) = index h (shape (4*h+3) k) := by
  simp only [family,List.map_append,List.map_replicate,atNat,zero_mul,zero_add]
  rw [ignore_zero hh,shape,eq,Nat.add_mul_div_left _ _ hk,Nat.add_mul_mod_self_left]
  rw [Nat.add_right_comm _ 1]

def checkClass (k b : ℕ) :=
  Poly.compare (b,7*k) (family b k 28) (family b 7 (4*k))

def periodTest (k : ℕ) :=
  (List.range (7*k)).all (fun r => checkClass k (15+r))

theorem class_sound (hk : 0 < k) (le : k ≤ 7) (hb : 0 < b)
    (cert : checkClass k b = true) (t : ℕ) :
    let h := b+7*k*t
    index h (shape (4*h+3) k) < index h (shape (4*h+3) 7) := by
  let h := b+7*k*t
  have hh : 0 < h := by unfold h; positivity
  have len := (family_length b 28 hk le).trans
    (family_length b (4*k) (by decide : 0 < 7) le_rfl).symm
  have u := Poly.sound_compare cert len t hh
  change index h _ < index h _ at u
  rw [family_value hh hk _ t (by unfold h;ring),
    family_value hh (by decide : 0 < 7) _ t (by unfold h;ring)] at u
  exact u

theorem period_sound (hk : 0 < k) (le : k ≤ 7) (hh : 15 ≤ h)
    (cert : periodTest k = true) :
    index h (shape (4*h+3) k) < index h (shape (4*h+3) 7) := by
  let r := (h-15)%(7*k)
  let t := (h-15)/(7*k)
  have hr : r < 7*k := Nat.mod_lt _ (by positivity)
  have eq : h = 15+r+7*k*t := by
    have m : r + 7*k*t = h-15 := Nat.mod_add_div _ _
    omega
  have test := List.all_eq_true.mp cert r (List.mem_range.mpr hr)
  have v := class_sound hk le (by omega : 0 < 15+r) test t
  rwa [eq]

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 30000 in
theorem all_periods : (List.range 6).all (fun i => periodTest (i+1)) = true := by
  decide +kernel

theorem seven_wins (hk : 0 < k) (le : k < 7) (hh : 15 ≤ h) :
    index h (shape (4*h+3) k) < index h (shape (4*h+3) 7) := by
  have t := List.all_eq_true.mp all_periods (k-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk] at t
  exact period_sound hk le.le hh t

end Order27.Balance
