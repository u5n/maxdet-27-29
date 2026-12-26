import Order29.Panel.Classify
import Order29.Panel.Area

/-!
# An integral null plane

The adjugate-derived matrix D determines two null vectors q and r. Their
possible coordinate pairs and all their mutual scalar products follow
from the two distinguished rows of D and the projection identity.
-/
namespace Exact.DoublePanel
open Matrix hiding col
open Exact.Panel (col inner)
variable {X : Sq 29} {T : SetN 29} {i j k l : I} {q r : V}

structure Plane (q r : V) (k : I) : Prop where
  pole : q k = -3 ∧ r k = 1
  shape : ∀ l, l ≠ k → Shape (q l) (r l)
  qq : dot q q = 112
  qr : dot q r = 21
  rr : dot r r = 28

theorem Plane.volume (h : Plane q r k) : DoublePanel.volume q r = 2695 := by
  rw [DoublePanel.volume,h.qq,h.qr,h.rr];decide

theorem Special.corner (h : Special X T j k) :
    D X T j j = 64 ∧ D X T k k = 280 ∧ D X T j k = -120 := by
  rw [h.diagonal,h.diagonal,off (Ne.symm h.ne),h.first_sum,h.second_sum,h.pivot_ip]
  decide

theorem Special.coords (h : Special X T j k) (l : I) :
    ∃ a b : ℤ, (l = k → a = -3 ∧ b = 1) ∧ (l ≠ k → Shape a b) ∧
      D X T j l = 32*a - 24*b ∧ D X T k l = 100*b - 60*a := by
  by_cases nk : l = k
  · subst l
    refine ⟨-3,1,?_⟩
    rw [h.corner.2.2,h.corner.2.1]
    simp
  by_cases nj : l = j
  · subst l
    refine ⟨2,0,?_⟩
    rw [h.corner.1,dsym X T k j,h.corner.2.2]
    simp [Ne.symm h.ne,Shape]
  have e := h.compatible h.ne nj (Ne.symm nk)
  rw [h.first_sum,h.second_sum,h.pivot_ip,h.ordinary nj nk] at e
  obtain ⟨s,x,y⟩ := coordinate_table _ ((h.col_digit l).short_mem (h.nf l))
    _ (h.inner_digit k l).mem e
  refine ⟨_,_,fun l => (nk l).elim,fun _ => s,?_,?_⟩
  · rw [off (Ne.symm nj),h.first_sum,h.ordinary nj nk,← x]
    ring
  rw [off (Ne.symm nk),h.second_sum]
  exact y

theorem dot_lin (x q r : V) (a b : ℤ) :
    dot x (fun l => a*q l - b*r l) = a*dot x q - b*dot x r := by
  simp only [dot,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Special.null (h : Special X T j k)
    (u : ∀ l, D X T j l = 32*q l - 24*r l) (v : ∀ l, D X T k l = 100*r l - 60*q l) :
    Null X T q ∧ Null X T r := by
  have pair (i) (hi : i ∈ T) : dot (X i) q = 0 ∧ dot (X i) r = 0 := by
    have e (m) : dot (X i) (D X T m) = 0 := by
      have z := h.ortho hi m
      simp only [Matrix.mul_apply,show ∀ l, D X T l m = D X T m l from fun l => dsym _ _ l m] at z
      exact z
    have a := e j
    have b := e k
    rw [funext u,dot_lin] at a
    rw [funext v,dot_lin] at b
    constructor <;> linarith only [a,b]
  exact ⟨fun i hi => (pair i hi).1,fun i hi => (pair i hi).2⟩

theorem Special.norms (h : Special X T j k)
    (u : ∀ l, D X T j l = 32*q l - 24*r l) (v : ∀ l, D X T k l = 100*r l - 60*q l) :
    dot q q = 112 ∧ dot q r = 21 ∧ dot r r = 28 := by
  have e (a b) : dot (D X T a) (D X T b) = 1540 * D X T a b := h.project _ _
  have a := e j j
  have b := e k k
  have c := e j k
  rw [h.corner.1,funext u,dot_lin,dot_swap _ q,dot_swap _ r,dot_lin,dot_lin,dot_swap r q] at a
  rw [h.corner.2.1,funext v,dot_lin,dot_swap _ r,dot_swap _ q,dot_lin,dot_lin,dot_swap r q] at b
  rw [h.corner.2.2,funext u,funext v,dot_lin,dot_swap _ r,dot_swap _ q,
    dot_lin,dot_lin,dot_swap r q] at c
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,c]

theorem Special.plane (h : Special X T j k) :
    ∃ q r, Plane q r k ∧ Null X T q ∧ Null X T r := by
  choose q r a b u v using h.coords
  obtain ⟨s,t,w⟩ := h.norms u v
  exact ⟨q,r,⟨a k rfl,b,s,t,w⟩,h.null u v⟩

end Exact.DoublePanel
