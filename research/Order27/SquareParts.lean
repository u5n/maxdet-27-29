import Order27.Weights
import Mathlib.Data.Nat.Sqrt

/-! # A kernel-checked census of the large square partition values

The checker follows the same take-or-skip recursion as Exact.Blocks,
additionally keeping the chosen parts. A positive result is used only
via the completeness theorem below.
-/
namespace Order27
open Exact.Blocks

def summit : List ℕ := [5,5,5,4,4,4]
def tamura : List ℕ := [7,7,7,6]
def p10 : List ℕ := [10,4,2,2,2,2,2,1,1,1]
def p9 : List ℕ := [9,4,3,3,3,1,1,1,1,1]
def p8 : List ℕ := [8,3,3,3,3,3,1,1,1,1]
def p64 : List ℕ := [6,6,4,4,4,1,1,1]
def p62 : List ℕ := [6,6,4,2,2,2,2,2,1]
def p3 : List ℕ := [3,3,3,3,3,3,3,3,3]

def squareParts := [tamura,p10,p9,p8,p64,p62,p3]

def checkLeaf (d : ℕ) (L : List ℕ) : Bool :=
  (decide (d < 204700000000^2) || decide (L = summit)) &&
  (decide (d < 198087192576^2) || decide (d.sqrt^2 ≠ d) || decide (L ∈ squareParts))

def census : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, m, r, p, w, rev =>
    if m = 0 then checkLeaf (4*p-w) rev.reverse
    else if r = 0 then true
    else census f m (r-1) p w rev &&
      (if r ≤ m then census f (m-r) r (p*c r) (w*c r + p*r*6^(r-1)) (r::rev)
       else true)

theorem census_sound {f m r p w : ℕ} {rev : List ℕ}
    (h : census f m r p w rev = true) (L : List ℕ) (hl : fits r L = true) (hs : L.sum = m) :
    checkLeaf (weight p w L) (rev.reverse ++ L) = true := by
  induction f generalizing m r p w rev L with
  | zero => simp [census] at h
  | succ f ih =>
    cases L with
    | nil =>
      simp only [List.sum_nil] at hs
      subst m
      simpa [census,weight] using h
    | cons a L =>
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [List.sum_cons] at hs
      have hm : m ≠ 0 := by omega
      have hr : r ≠ 0 := by omega
      simp only [census, ite_eq_right hm, ite_eq_right hr, Bool.and_eq_true] at h
      by_cases e : a = r
      · subst a
        rw [ite_eq_left (show r ≤ m by omega)] at h
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,weight]
          using ih h.2 L hl.2 (by omega)
      · apply ih h.1 _ _ (List.sum_cons.trans hs)
        simp only [fits, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega,hl.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 35000000 in
theorem census27 : census 55 27 27 1 0 [] = true := by decide +kernel

theorem leaf27 {L : List ℕ} (valid : fits 27 L = true) (total : L.sum = 27) :
    checkLeaf (value 6 L) L = true := by
  rw [value_six]
  simpa only [List.reverse_nil,List.nil_append] using census_sound census27 L valid total

theorem summit_only {L : List ℕ} (valid : fits 27 L = true) (total : L.sum = 27)
    (large : 204700000000^2 ≤ value 6 L) : L = summit := by
  have test := leaf27 valid total
  simp only [checkLeaf,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  exact test.1.resolve_left large.not_gt

theorem square_only {L : List ℕ} {k : ℕ} (valid : fits 27 L = true) (total : L.sum = 27)
    (large : 198087192576 ≤ k) (square : value 6 L = k^2) : L ∈ squareParts := by
  have test := leaf27 valid total
  simp only [checkLeaf,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,square,Nat.sqrt_eq'] at test
  have ge : 198087192576^2 ≤ k^2 := Nat.pow_le_pow_left large _
  exact test.2.resolve_left (not_or.mpr ⟨ge.not_gt,fun e => e rfl⟩)

end Order27
