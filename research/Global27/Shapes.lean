import Exact.Partition

/-! # The 1291 possible terminal partitions of a strict improvement -/
namespace Global27.Hull
open Exact.Blocks
abbrev target : ℕ := 198087192576^2

def choices : ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_,_,_ => []
  | f+1,m,r,p,w =>
    if m = 0 then (if target < 4*p-w then [[]] else [])
    else if r = 0 then []
    else choices f m (r-1) p w ++
      (if r ≤ m then
        (choices f (m-r) r (p*c r) (w*c r+p*r*6^(r-1))).map (r :: ·)
      else [])

def shapes := choices 55 27 27 1 0

theorem picked {p w m r f : ℕ} {L : List ℕ}
    (good : fits r L = true) (total : L.sum=m) (fuel : r+m<f)
    (high : target < weight p w L) :
    L ∈ choices f m r p w := by
  induction f generalizing p w m r L with
  | zero => omega
  | succ f ih =>
    cases L with
    | nil =>
      rw [List.sum_nil] at total
      rw [weight] at high
      simp [choices,←total,high]
    | cons a L =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at good
      rw [List.sum_cons] at total
      have hm : m ≠ 0 := by omega
      have hr : r ≠ 0 := by omega
      rw [choices,ite_eq_right hm,ite_eq_right hr,List.mem_append]
      by_cases e : a=r
      · subst a
        right
        rw [ite_eq_left (by omega : r ≤ m),List.mem_map]
        rw [weight] at high
        exact ⟨L,ih good.2 (by omega) (by omega) high,rfl⟩
      left
      refine ih ?_ (List.sum_cons.trans total) (by omega) high
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,good.2⟩

theorem member {L : List ℕ} (good : fits 27 L = true) (total : L.sum=27)
    (high : target < weight 1 0 L) : L ∈ shapes :=
  picked good total (by decide : 27+27<55) high

def bounds (L : List ℕ) :=
  decide (5 ≤ L.length ∧ L.length ≤ 12 ∧
    (L.take 1).sum ≤ 11 ∧ (L.take 2).sum ≤ 17 ∧
    (L.take 3).sum ≤ 22 ∧ (L.take 4).sum ≤ 26)

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

theorem check : shapes.length = 1291 ∧ shapes.all bounds = true := by decide +kernel

theorem sizes {L : List ℕ} (mem : L ∈ shapes) :
    5 ≤ L.length ∧ L.length ≤ 12 ∧
    (L.take 1).sum ≤ 11 ∧ (L.take 2).sum ≤ 17 ∧
    (L.take 3).sum ≤ 22 ∧ (L.take 4).sum ≤ 26 :=
  of_decide_eq_true (List.all_eq_true.mp check.2 L mem)

end Global27.Hull
