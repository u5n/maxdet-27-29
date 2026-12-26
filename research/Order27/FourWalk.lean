import Order27.FourKeys
import Order27.FourProof
import Order27.MinorMark

/-! # The principal-deletion census at the Tamura threshold -/
namespace Order27.Four
open Three Exact.Blocks
open Extensions (gross target)

def check (L : List ℕ) :=
  let p := prodPart 6 L
  let w := partSum 6 L
  if gross p w 0 < target floorSquare p then true
  else if deletionMark 6 L = 0 then scan L (fun D => decide ((L,D) ∈ catalogue))
  else true

def walk : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | f+1, m, r, rev =>
    if m = 0 then check rev.reverse
    else if r = 0 then true
    else walk f m (r-1) rev &&
      (if r ≤ m then walk f (m-r) r (r::rev) else true)

theorem splitWalk {f m r : ℕ} {rev : List ℕ} (hm : 0 < m) (hr : 0 < r) (le : r ≤ m)
    (a : walk f m (r-1) rev = true) (b : walk f (m-r) r (r::rev) = true) :
    walk (f+1) m r rev = true := by
  rw [walk,ite_eq_right hm.ne',ite_eq_right hr.ne',ite_eq_left le,a,b]
  rfl

theorem skipWalk {f m r : ℕ} {rev : List ℕ} (hm : 0 < m) (hr : m < r)
    (a : walk f m (r-1) rev = true) : walk (f+1) m r rev = true := by
  rw [walk,ite_eq_right hm.ne',ite_eq_right (hm.trans hr).ne',ite_eq_right hr.not_ge,a]
  rfl

theorem walk_sound {f m r : ℕ} {rev : List ℕ}
    (h : walk f m r rev = true) (L : List ℕ) (hl : fits r L = true) (hs : L.sum = m) :
    check (rev.reverse ++ L) = true := by
  induction f generalizing m r rev L with
  | zero => simp [walk] at h
  | succ f ih =>
    cases L with
    | nil =>
      simp only [List.sum_nil] at hs
      subst m
      simpa [walk] using h
    | cons a L =>
      simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hl
      simp only [List.sum_cons] at hs
      have hm : m ≠ 0 := by omega
      have hr : r ≠ 0 := by omega
      simp only [walk,ite_eq_right hm,ite_eq_right hr,Bool.and_eq_true] at h
      by_cases e : a = r
      · subst a
        rw [ite_eq_left (show r ≤ m by omega)] at h
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
          using ih h.2 L hl.2 (by omega)
      · apply ih h.1 _ _ (List.sum_cons.trans hs)
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨by omega,hl.2⟩

def costTotal (L : List ℕ) (D : List Box) :=
  let p := prodPart 6 L
  net p (partSum 6 L) (energy p L D) (occupancy p L D)

theorem coverage (all : walk 53 26 26 [] = true) {L : List ℕ} {D : List Box} {k : ℕ}
    (v : fits 26 L = true) (s : L.sum = 26) (valid : Valid L D)
    (ord : Sorted 0 0 L D) (localOk : deletionMark 6 L = 0)
    (big : 198087192576 ≤ k) (square : costTotal L D = 96*prodPart 6 L*k^2) :
    (L,D) ∈ catalogue := by
  let p := prodPart 6 L
  have lo : target floorSquare p ≤ 96*p*k^2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _)
  have start : target floorSquare p ≤ gross p (partSum 6 L) 0 := by
    rw [← show costTotal L D = 96*p*k^2 from square] at lo
    exact lo.trans ((Nat.sub_le _ _).trans (gross_anti (Nat.zero_le _)))
  have h := walk_sound all L v s
  rw [List.reverse_nil,List.nil_append,check,ite_eq_right start.not_gt,ite_eq_left localOk,
    scan] at h
  have hit := visit_sound h valid ord (prod_pos (by decide) L) lo
    (by simpa only [Nat.zero_add,costTotal] using square)
  exact of_decide_eq_true hit

end Order27.Four
