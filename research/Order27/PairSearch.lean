import Order27.PairTest

/-! # Soundness of the arithmetic search on the 25-point core -/
namespace Order27.PairBound
open Tri (Column Label Link third pairs minor joinLink)
open Forced (d z)
variable {L : List ℕ} {p w k : ℕ} {a : Link} {x y : Column} {table : List Label}

theorem blocked_of (h : check table p w L x y a = true)
    (pos : 0 < scale p w) (big : third ≤ k^2)
    (eq : d p w * minor x y a = scale p w*k^2) :
    Tri.blocked table L a = true := by
  have hi : threshold p w ≤ d p w * minor x y a := by
    rw [eq,threshold]
    exact Nat.mul_le_mul_left _ big
  unfold check at h
  dsimp only at h
  rw [ite_eq_right hi.not_gt,eq,Nat.mul_div_cancel_left _ pos,Nat.sqrt_eq'] at h
  simpa only [ite_true,ite_eq_left] using h

theorem pair_sound {D : List Four.Box} {o : Bool}
    (h : pairTest table p w L x y = true)
    (v : D ∈ pairs L x.xs y.xs)
    (hi : threshold p w ≤ d p w*x.val*y.val) :
    check table p w L x y (joinLink p w L x y D o) = true := by
  rw [pairTest,ite_eq_right hi.not_gt] at h
  have b := List.all_eq_true.mp h D v
  rw [Bool.and_eq_true] at b
  cases o
  · exact b.1
  · exact b.2

theorem fork {table : List Label} {f m r : ℕ} {rev : List ℕ} (hm : 0 < m)
    (hr : 0 < r) (le : r ≤ m) (a : survey table f m (r-1) rev = true)
    (b : survey table f (m-r) r (r::rev) = true) :
    survey table (f+1) m r rev = true := by
  rw [survey,ite_eq_right hm.ne',ite_eq_right hr.ne',ite_eq_left le,a,b]
  rfl

theorem pass {table : List Label} {f m r : ℕ} {rev : List ℕ} (hm : 0 < m)
    (hr : m < r) (a : survey table f m (r-1) rev = true) :
    survey table (f+1) m r rev = true := by
  rw [survey,ite_eq_right hm.ne',ite_eq_right (hm.trans hr).ne',ite_eq_right hr.not_ge,a]
  rfl

open Exact.Blocks

theorem survey_sound {table : List Label} {f m r : ℕ} {rev : List ℕ}
    (h : survey table f m r rev = true) (L : List ℕ)
    (hl : fits r L = true) (hs : L.sum = m) :
    audit table (rev.reverse ++ L) = true := by
  induction f generalizing m r rev L with
  | zero => simp [survey] at h
  | succ f ih =>
    cases L with
    | nil =>
      simp only [List.sum_nil] at hs
      subst m
      simpa [survey] using h
    | cons a L =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hl
      simp only [List.sum_cons] at hs
      have hm : m ≠ 0 := by omega
      have hr : r ≠ 0 := by omega
      simp only [survey,ite_eq_right hm,ite_eq_right hr,Bool.and_eq_true] at h
      by_cases e : a = r
      · subst a
        rw [ite_eq_left (show r ≤ m by omega)] at h
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
          using ih h.2 L hl.2 (by omega)
      · apply ih h.1 _ _ (List.sum_cons.trans hs)
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨by omega,hl.2⟩

end Order27.PairBound
