import Order27.TriOrder
import Order27.DuoSurvey

/-! # The accepted combinations of three pairwise overlaps -/
namespace Order27.Tri
open Four (Box Valid)
open Forced (d z)
variable {L : List ℕ} {p w m : ℕ} {D : List Box} {x y u : Column}
variable {a b c : Link} {table : List Label}

theorem pairs_mem (v : Valid L D) :
    D ∈ pairs L (D.map Duo.fst) (D.map Duo.snd) := by
  induction v with
  | nil => exact List.mem_singleton_self []
  | @cons r t L D h _ ih =>
    unfold Four.Box.ok at h
    simp only [List.map_cons,pairs,List.mem_flatMap,Duo.fst,Duo.snd]
    refine ⟨t.three,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left (by omega),List.mem_map]
    exact ⟨D,ih,by cases t;simp⟩

theorem link_mem {o : Bool} (v : D ∈ pairs L x.xs y.xs)
    (le : limit p w ≤ d p w*minor x y (joinLink p w L x y D o)*m) :
    joinLink p w L x y D o ∈ links p w m L x y := by
  have hi := le.trans (Nat.mul_le_mul_right m
    (Nat.mul_le_mul_left (d p w) (Nat.sub_le _ _)))
  rw [← Nat.mul_assoc] at hi
  rw [links,ite_eq_right hi.not_gt,List.mem_flatMap]
  refine ⟨D,v,?_⟩
  rw [List.mem_filterMap]
  refine ⟨o,by cases o <;> simp,?_⟩
  exact ite_eq_left le

theorem test_sound {H : List Column} (h : test table p w m L H = true)
    (ord : Ordered H x y u)
    (large : limit p w ≤ d p w*x.val*y.val*u.val)
    (ha : a ∈ links p w m L x y) (hb : b ∈ links p w m L x u)
    (hc : c ∈ links p w m L y u) :
    triple table p w L x y u a b c = true := by
  obtain ⟨A,S,B,T,e,f,g⟩ := ord
  unfold test at h
  have m1 := after_sound h e
  have m2 := after_sound m1 f
  dsimp only at m2
  rw [ite_eq_right (by simpa using List.ne_nil_of_mem ha)] at m2
  have m3 := List.all_eq_true.mp m2 u g
  rw [ite_eq_right large.not_gt] at m3
  rw [ite_eq_right (by simpa using List.ne_nil_of_mem hb)] at m3
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp m3 a ha) b hb) c hc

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

end Order27.Tri
