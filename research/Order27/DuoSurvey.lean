import Order27.DuoTest
import Order27.Values

/-! # Soundness of prefix pruning for two-column extensions -/
namespace Order27.Duo
open Four (Box Valid)
open Extensions (simple load occupancy)
open Forced (d z P M)
open Exact.Blocks

theorem gate_anti {p w a b f A B F : ℕ} (h : a ≤ A) (k : b ≤ B) (j : f ≤ F) :
    gate p w A B F ≤ gate p w a b f := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  refine (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)) _).trans ?_
  apply Nat.sub_le_sub_left
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))

def spillTotal (p : ℕ) (L : List ℕ) (D : List Box) :=
  extra p L (D.map fst) + extra p L (D.map snd)

theorem visit_sound {p w limit a b f : ℕ} {test : List Box → Bool}
    {L : List ℕ} {D rev : List Box}
    (h : visit p w limit test L a b f rev = true) (v : Valid L D)
    (hi : limit ≤ gate p w (a+spillTotal p L D)
      (b+occupancy p L (D.map fst)) (f+occupancy p L (D.map snd))) :
    test (rev.reverse ++ D) = true := by
  induction v generalizing a b f rev with
  | nil => simpa only [visit,List.append_nil] using h
  | @cons r t L D valid _ ih =>
    rw [visit] at h
    have mem := Four.mem_sortBoxes.mp (Four.option_mem valid)
    have g := List.all_eq_true.mp h t mem
    simp only [spillTotal,List.map_cons,extra,occupancy] at hi
    have k : limit ≤ gate p w (a+spill p r (fst t)+spill p r (snd t))
        (b+load p r (fst t)) (f+load p r (snd t)) :=
      hi.trans (gate_anti (by omega) (by omega) (by omega))
    dsimp only at g
    rw [ite_eq_right k.not_gt] at g
    rw [List.append_cons]
    have u := ih g (by unfold spillTotal;convert hi using 2 <;> omega)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using u

def Hit (s p w : ℕ) (L : List ℕ) (D : List Box) (o : Bool) : Prop :=
  meets s p w (diag p w L (D.map fst)) (diag p w L (D.map snd)) (encoded p w L D) o = true

theorem check_sound {s : ℕ} {L : List ℕ} {D : List Box} {o : Bool}
    {test : List Box → Bool → Bool}
    (ok : check s L test = true) (v : Valid L D)
    (hi : 64*s*(z (P L) (M L))^2 ≤ gate (P L) (M L) (spillTotal (P L) L D)
      (occupancy (P L) L (D.map fst)) (occupancy (P L) L (D.map snd)))
    (hit : Hit s (P L) (M L) L D o) :
    simple L (D.map fst) = true ∨ simple L (D.map snd) = true ∨ test D o = true := by
  have start := hi.trans (gate_anti (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  unfold check at ok
  dsimp only at ok
  rw [ite_eq_right start.not_gt] at ok
  have h := visit_sound ok v (by simpa only [Nat.zero_add] using hi)
  rw [List.reverse_nil,List.nil_append,tip] at h
  by_cases a : simple L (D.map fst) = true
  · exact .inl a
  by_cases b : simple L (D.map snd) = true
  · exact .inr (.inl b)
  right;right
  unfold Hit P M at hit
  cases o <;> simp [a,b,hit] at h
  · exact h.1
  · exact h.2

abbrev Key := List ℕ × List Box × Bool

def audit (keys : List Key) (L : List ℕ) :=
  check second L (fun D o => decide ((L,D,o) ∈ keys))

def survey (keys : List Key) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | f+1, m, r, rev =>
    if m = 0 then audit keys rev.reverse
    else if r = 0 then true
    else survey keys f m (r-1) rev &&
      (if r ≤ m then survey keys f (m-r) r (r::rev) else true)

theorem fork {keys : List Key} {f m r : ℕ} {rev : List ℕ} (hm : 0 < m)
    (hr : 0 < r) (le : r ≤ m) (a : survey keys f m (r-1) rev = true)
    (b : survey keys f (m-r) r (r::rev) = true) :
    survey keys (f+1) m r rev = true := by
  rw [survey,ite_eq_right hm.ne',ite_eq_right hr.ne',ite_eq_left le,a,b]
  rfl

theorem pass {keys : List Key} {f m r : ℕ} {rev : List ℕ} (hm : 0 < m)
    (hr : m < r) (a : survey keys f m (r-1) rev = true) :
    survey keys (f+1) m r rev = true := by
  rw [survey,ite_eq_right hm.ne',ite_eq_right (hm.trans hr).ne',ite_eq_right hr.not_ge,a]
  rfl

theorem survey_sound {keys : List Key} {f m r : ℕ} {rev : List ℕ}
    (h : survey keys f m r rev = true) (L : List ℕ)
    (hl : fits r L = true) (hs : L.sum = m) :
    audit keys (rev.reverse ++ L) = true := by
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

end Order27.Duo
