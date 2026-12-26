import Archive27.Mask
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Signed integer convolution in positional notation

All products below use the ordinary kernel arithmetic on natural and
integer numbers. The width condition is explicit and also bounds the
coefficients that are not read out.
-/
namespace Global27.Packed
open Finset
open Archive27 (lane spread ones lane_spread)

abbrev FunctionZ := ℕ → ℤ

def poly (w n : ℕ) (f : FunctionZ) := ∑ k ∈ range n, f k * (2:ℤ)^(w*k)

def term (m : ℕ) (f g : FunctionZ) (k j : ℕ) :=
  if j ≤ k ∧ k-j < m then f (k-j) * g j else 0

def coeff (m n : ℕ) (f g : FunctionZ) (k : ℕ) :=
  ∑ j ∈ range n, term m f g k j

variable {w m n u v k j : ℕ} {f g : FunctionZ} {x y : ℤ}

theorem times_term (w m n : ℕ) (f g : FunctionZ) (j : ℕ) (hj : j < n) :
    (poly w m f) * (g j * (2:ℤ)^(w*j)) =
    ∑ k ∈ range (m+n), term m f g k j * (2:ℤ)^(w*k) := by
  let a := fun k => term m f g k j * (2:ℤ)^(w*k)
  change _ = ∑ k ∈ range (m+n), a k
  have preSum : ∑ k ∈ range j, a k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have h := mem_range.mp hk
    simp [a,term,h.not_ge]
  have postSum : ∑ k ∈ range (n-j), a (j+(m+k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [a,term]
  rw [show m+n=j+(m+(n-j)) by omega,sum_range_add,preSum,zero_add,
    sum_range_add,postSum,add_zero,poly,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have t : j ≤ j+i ∧ j+i-j < m := by have := mem_range.mp hi;omega
  dsimp only [a]
  rw [term,ite_eq_left t,Nat.add_sub_cancel_left,Nat.mul_add,pow_add]
  ring

theorem convolution (w m n : ℕ) (f g : FunctionZ) :
    poly w m f * poly w n g = poly w (m+n) (coeff m n f g) := by
  unfold poly
  rw [Finset.mul_sum]
  simp_rw [coeff,Finset.sum_mul]
  rw [Finset.sum_comm (s:=range (m+n))]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact (Finset.sum_mul _ _ _).symm.trans (times_term w m n f g j (mem_range.mp hj))

theorem coeff_abs {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ i < m, |f i| ≤ a) (hg : ∀ i < n, |g i| ≤ b) (k : ℕ) :
    |coeff m n f g k| ≤ n*(a*b) := by
  unfold coeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range n, a*b := by
      refine Finset.sum_le_sum fun j hj => ?_
      unfold term
      split
      · rename_i e
        rw [abs_mul]
        exact mul_le_mul (hf _ e.2) (hg j (mem_range.mp hj)) (abs_nonneg _) ha
      rw [abs_zero]
      exact mul_nonneg ha hb
    _ = _ := by simp

theorem spread_poly (w n : ℕ) (f : ℕ → ℕ) :
    (spread w f n:ℤ) = poly w n (fun i => (f i:ℤ)) := by
  induction n with
  | zero => simp [spread,poly]
  | succ n ih =>
    rw [spread,Nat.shiftLeft_eq,poly,sum_range_succ,Nat.cast_add,Nat.cast_mul,ih]
    push_cast
    rfl

theorem spread_lane (w n x : ℕ) :
    spread w (lane w x) n = x % 2^(w*n) := by
  induction n with
  | zero => simp [spread,Nat.mod_one]
  | succ n ih =>
    rw [spread,ih,Nat.shiftLeft_eq,lane,Nat.mul_succ,pow_add,←Nat.mod_mul_right_div_self]
    rw [Nat.mul_comm _ (2^(w*n))]
    have h := Nat.mod_add_div (x % (2^(w*n)*2^w)) (2^(w*n))
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at h
    exact h

theorem poly_lane (w n x : ℕ) (hx : x < 2^(w*n)) :
    poly w n (fun i => (lane w x i:ℤ)) = x := by
  rw [←spread_poly,spread_lane,Nat.mod_eq_of_lt hx]

theorem ones_poly (hw : 0 < w) (n : ℕ) (b : ℤ) :
    (ones w n:ℤ) * b = poly w n (fun _ => b) := by
  have eq : ones w n = spread w (fun _ => 1) n := by
    rw [ones,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
      ←Archive27.spread_geom,Nat.add_sub_cancel,
      Nat.mul_div_cancel _ (by have := Nat.one_lt_two_pow hw.ne';omega)]
  rw [eq,spread_poly,poly,poly,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem signed_poly (hw : 0 < w) (hx : u < 2^(w*n)) (a : ℤ) :
    (u:ℤ) - (ones w n:ℤ)*a = poly w n (fun i => (lane w u i:ℤ)-a) := by
  rw [ones_poly hw,←poly_lane w n u hx,poly,poly,poly,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

end Global27.Packed
