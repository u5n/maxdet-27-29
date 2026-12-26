import Order27.ExtensionData

/-! # Complete branch and bound on the one-point statistics

The pruning test ignores the entire square penalty and the costs of
all blocks still to be processed. Both are nonnegative. The verification
theorems quantify over the test performed at a surviving leaf.
-/
namespace Order27.Extensions
open Exact.Blocks

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | b+1, f => f b && every b f

theorem every_sound {b t : ℕ} {f : ℕ → Bool}
    (ok : every b f = true) (ht : t < b) : f t = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [every, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with e|e
    · exact e.symm ▸ ok.1
    · exact ih ok.2 e

abbrev Test := ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → Bool

def scan (S p w : ℕ) (test : List ℕ → ℕ → ℕ → Bool) :
    List ℕ → List ℕ → ℕ → ℕ → Bool
  | [], rev, a, b =>
    if net p w a b < target S p then true else test rev.reverse a b
  | r::L, rev, a, b =>
    if gross p w a < target S p then true else
    every (r+1) fun t => scan S p w test L (t::rev) (a + cost p r t) (b + load p r t)

theorem scan_sound {S p w : ℕ} {test : List ℕ → ℕ → ℕ → Bool}
    {L ts rev : List ℕ} {a b : ℕ}
    (ok : scan S p w test L rev a b = true) (ct : Counts L ts)
    (score : target S p ≤ net p w (a + energy p L ts) (b + occupancy p L ts)) :
    test (rev.reverse ++ ts) (a + energy p L ts) (b + occupancy p L ts) = true := by
  induction ct generalizing a b rev with
  | nil =>
    simp only [energy,occupancy,Nat.add_zero,List.append_nil] at score ⊢
    rwa [scan,ite_eq_right score.not_gt] at ok
  | @cons r t L ts ht _ ih =>
    have cap : target S p ≤ gross p w a := by
      refine score.trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ?_))
      exact Nat.sub_le_sub_left (Nat.le_add_right _ _) _
    rw [scan,ite_eq_right cap.not_gt] at ok
    simp only [energy,occupancy,← Nat.add_assoc] at score ⊢
    have branch := every_sound ok (Nat.lt_succ_of_le ht)
    have sub := ih branch score
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using sub

def survey (S : ℕ) (test : Test) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1, m, r, p, w, rev =>
    if m = 0 then scan S p w (test p w rev.reverse) rev.reverse [] 0 0
    else if r = 0 then true
    else survey S test f m (r-1) p w rev &&
      (if r ≤ m then survey S test f (m-r) r (p*c r) (w*c r + p*r*6^(r-1)) (r::rev)
       else true)

theorem survey_sound {S f m r p w : ℕ} {test : Test} {rev : List ℕ}
    (h : survey S test f m r p w rev = true) (L : List ℕ) (hl : fits r L = true)
    (hs : L.sum = m) :
    let u := p * prodPart 6 L
    let v := w * prodPart 6 L + p * partSum 6 L
    let parts := rev.reverse ++ L
    scan S u v (test u v parts) parts [] 0 0 = true := by
  induction f generalizing m r p w rev L with
  | zero => simp [survey] at h
  | succ f ih =>
    cases L with
    | nil =>
      simp only [List.sum_nil] at hs
      subst m
      simpa [survey,prodPart,partSum] using h
    | cons a L =>
      simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [List.sum_cons] at hs
      have hm : m ≠ 0 := by omega
      have hr : r ≠ 0 := by omega
      simp only [survey, ite_eq_right hm, ite_eq_right hr, Bool.and_eq_true] at h
      by_cases e : a = r
      · subst a
        rw [ite_eq_left (show r ≤ m by omega)] at h
        have p' : p * c r * prodPart 6 L = p * prodPart 6 (r::L) := by
          rw [prodPart, c, factor]
          ring
        have w' : (w*c r + p*r*6^(r-1))*prodPart 6 L + p*c r*partSum 6 L =
            w*prodPart 6 (r::L) + p*partSum 6 (r::L) := by
          rw [prodPart, partSum, c, factor, mass]
          ring
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,p',w']
          using ih h.2 L hl.2 (by omega)
      · apply ih h.1 _ _ (List.sum_cons.trans hs)
        simp only [fits, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega,hl.2⟩

theorem survey26 {S : ℕ} {test : Test} {L ts : List ℕ}
    (ok : survey S test 53 26 26 1 0 [] = true)
    (valid : fits 26 L = true) (total : L.sum = 26) (ct : Counts L ts)
    (big : large S L ts) :
    let p := prodPart 6 L
    test p (partSum 6 L) L ts (energy p L ts) (occupancy p L ts) = true := by
  have s := survey_sound ok L valid total
  simp only [one_mul,zero_mul,zero_add,List.reverse_nil,List.nil_append] at s
  have t := scan_sound s ct (by simpa only [large,zero_add] using big)
  simpa only [zero_add,List.reverse_nil,List.nil_append] using t

end Order27.Extensions
