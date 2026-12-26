import Archive27.Mask
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Evaluating quadratic scores on a packed box

The split into one quadratic and one linear recursive call per coordinate
avoids traversing the product space explicitly.  No bitwise assumption about
signed integers enters this part.  The coefficients here are natural numbers.
-/

namespace Archive27

open Finset

def lin (v : V) {s : Shape} (x : Point s) : ℕ :=
  ∑ i : Fin s.length, v i * x i

def quad (A : M) (b : V) (z : ℕ) {s : Shape} (x : Point s) : ℕ :=
  (∑ i : Fin s.length, ∑ j : Fin s.length, A i j * x i * x j) + lin b x + z

theorem lin_cons {s : Shape} {a : ℕ} (v : V) (i : ℕ) (x : Point s) :
    lin v (prepend (a := a) i x) = lin (sh v) x + v 0 * i := by
  unfold lin
  simp only [List.length_cons,Fin.sum_univ_succ]
  rw [add_comm]
  simp only [prepend,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,sh]

theorem quad_cons {s : Shape} {a : ℕ} (A : M) (b : V) (z i : ℕ) (x : Point s) :
    quad A b z (prepend (a := a) i x) =
      quad (tail A) (sh b) z x +
      (lin (fun j => A 0 (j+1) + A (j+1) 0) x + (b 0+A 0 0*i))*i := by
  unfold quad
  rw [lin_cons]
  simp only [List.length_cons, Fin.sum_univ_succ, prepend, Fin.cons_zero,
    Fin.cons_succ, Fin.val_zero, Fin.val_succ, tail, lin, add_mul, Finset.sum_add_distrib]
  have eq : (∑ j : Fin s.length, A 0 (j.val+1) * i * x j) =
      (∑ j : Fin s.length, A 0 (j.val+1) * x j) * i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq,← Finset.sum_mul]
  ring

theorem packL_plot {w : ℕ} (hw : 0 < w) (s : Shape) (v : V) :
    packL w s v = plot w s (fun x => lin v x) := by
  induction s generalizing v with
  | nil => simp [packL,plot,lin]
  | cons c s ih =>
    simp only [packL,plot,lin_cons,ih,plot_add,plot_const hw]
    by_cases hc : c = 0
    · simp [hc,spread]
    · simp [hc,mul_assoc]

theorem packQ_plot {w : ℕ} (hw : 0 < w) (s : Shape) (A : M) (b : V) (z : ℕ) :
    packQ w s A b z = plot w s (fun x => quad A b z x) := by
  induction s generalizing A b with
  | nil => simp [packQ,plot,quad,lin]
  | cons c s ih =>
    simp only [packQ,plot,quad_cons,ih,packL_plot hw,plot_add,plot_mul,plot_const hw]
    by_cases hc : c = 0
    · simp [hc,spread]
    · simp [hc]

theorem box_total {s : Shape} {x : Point s} (hx : Box s x) :
    ∑ i : Fin s.length, x i ≤ s.sum := by
  induction s with
  | nil => simp
  | cons c s ih =>
    simp only [List.length_cons, Fin.sum_univ_succ,List.sum_cons]
    exact Nat.add_le_add (hx 0) (ih (fun i => hx i.succ))

theorem score_bound {s : Shape} {x : Point s} (hs : s.sum ≤ 27) (hx : Box s x)
    {A : M} {b : V} {z m w : ℕ} (ha : ∀ i j, A i j ≤ m) (hb : ∀ i, b i ≤ m)
    (hz : z ≤ m) (hm : 0 < m) (hw : m * 1024 ≤ 2^w) :
    quad A b z x < 2^w := by
  let L := ∑ i : Fin s.length, x i
  have hL : L ≤ 27 := le_trans (box_total hx) hs
  have h₁ : lin b x ≤ m * 27 := by
    apply le_trans _ (Nat.mul_le_mul_left m hL)
    unfold lin L
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hb _)
  have h₂ : (∑ i : Fin s.length, ∑ j : Fin s.length, A i j * x i * x j) ≤
      m * 27 * 27 := by
    apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left m hL) hL)
    unfold L
    have hmL : m * (∑ i : Fin s.length, x i) = ∑ i : Fin s.length, m*x i :=
      Finset.mul_sum ..
    rw [hmL, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ha _ _))
  unfold quad
  omega

end Archive27
