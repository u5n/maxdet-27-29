import Order27.TriTest
import Order27.DuoGate
import Order27.DuoSize

/-! # Certified individual column bounds for a three-point extension -/
namespace Order27.Tri
open Extensions (Counts occupancy load Ordinary digits simple)
open Duo (extra spill)
open Forced (d z Core P M form)
variable {L : List ℕ} {p w a b : ℕ} {ts : List ℕ}

theorem cap_anti {A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) : cap p w A B ≤ cap p w a b := by
  apply Nat.mul_le_mul_left
  refine (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ha _)) _).trans ?_
  apply Nat.sub_le_sub_left
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem visit_sound {R rev : List ℕ} {keep : ℕ → Bool}
    (v : Counts R ts) (mono : ∀ {s t}, s ≤ t → keep s = true → keep t = true)
    (s : simple L (rev.reverse ++ ts) = false)
    (hi : keep (val p w L (rev.reverse ++ ts)) = true)
    (up : val p w L (rev.reverse ++ ts) ≤
      cap p w (a+extra p R ts) (b+occupancy p R ts)) :
    column p w L (rev.reverse ++ ts) ∈ visit p w L keep R a b rev := by
  induction v generalizing a b rev with
  | nil =>
    simp only [List.append_nil] at s hi ⊢
    rw [visit]
    simp only [s,Bool.false_eq_true,ite_false]
    have e : keep (column p w L rev.reverse).val = true := hi
    rw [ite_eq_left e]
    exact List.mem_singleton_self _
  | @cons r t R ts le _ ih =>
    rw [visit,List.mem_flatMap]
    refine ⟨t,List.mem_range.mpr (Nat.lt_succ_of_le le),?_⟩
    rw [extra,occupancy,← Nat.add_assoc,← Nat.add_assoc] at up
    have u := mono (up.trans (cap_anti (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hi
    dsimp only
    rw [ite_eq_left u]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (rev:=t::rev) (a:=a+spill p r t) (b:=b+load p r t)
        (by simpa using s) (by simpa using hi) (by simpa using up)

theorem val_eq {x : Fin L.sum → ℚ} (c : Core L) (u : Ordinary x)
    (h : form L x x < 27) :
    (val (P L) (M L) L (digits L x):ℚ) =
      4*(z (P L) (M L):ℚ)*(27-form L x x) := by
  rw [val,Nat.cast_mul,Nat.cast_ofNat,Duo.short_diag c u h,mul_assoc]

theorem cap_val {x : Fin L.sum → ℚ} (c : Core L) (u : Ordinary x)
    (h : form L x x < 27) :
    val (P L) (M L) L (digits L x) ≤
      cap (P L) (M L) (extra (P L) L (digits L x)) (occupancy (P L) L (digits L x)) := by
  have t := Duo.half_estimate c u
  let A := extra (P L) L (digits L x)
  have e : 672*(P L:ℚ)-24*M L-A ≤ ↑(672*P L-24*M L-A : ℕ) := by
    apply le_trans _ (Forced.trunc _ _)
    have s := Forced.trunc (672*P L) (24*M L)
    push_cast at s
    exact sub_le_sub s le_rfl
  apply Nat.cast_le (α:=ℚ) |>.mp
  rw [val_eq c u h,cap,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (Forced.trunc _ _)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  exact t.trans (sub_le_sub (mul_le_mul_of_nonneg_left e c.d_pos.le) le_rfl)

variable {x : Fin L.sum → ℚ}

structure Active (L : List ℕ) (x : Fin L.sum → ℚ) : Prop where
  core : Core L
  ord : Ordinary x
  low : form L x x < 27
  bad : Extensions.simple L (digits L x) = false

abbrev col (L : List ℕ) (x : Fin L.sum → ℚ) := column (P L) (M L) L (digits L x)
abbrev best (L : List ℕ) := firstPass (P L) (M L) L
abbrev pool (L : List ℕ) := nextPass (P L) (M L) (best L) L

theorem le_top {x : Column} {S : List Column} (h : x ∈ S) : x.val ≤ top S := by
  induction S with
  | nil => simp at h
  | cons y S ih =>
    rw [top]
    rcases List.mem_cons.mp h with rfl|mem
    · exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

namespace Active
variable (active : Active L x)
include active

theorem val_cast : ((col L x).val:ℚ) = 4*(z (P L) (M L):ℚ)*(27-form L x x) :=
  val_eq active.core active.ord active.low

theorem pos : 0 < (col L x).val := by
  apply Nat.cast_pos (α:=ℚ) |>.mp
  rw [active.val_cast]
  exact mul_pos (mul_pos (by norm_num) active.core.z_pos) (sub_pos.mpr active.low)

theorem cap_zero : (col L x).val ≤ cap (P L) (M L) 0 0 :=
  (cap_val active.core active.ord active.low).trans (cap_anti (Nat.zero_le _) (Nat.zero_le _))

theorem first (hi : limit (P L) (M L) ≤ d (P L) (M L)*(col L x).val^3) :
    (col L x).val ≤ best L := by
  apply le_top
  apply visit_sound (Extensions.digits_valid _ _) _ _ _ _
  · intro s t le h
    exact decide_eq_true ((of_decide_eq_true h).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left le 3)))
  · exact active.bad
  · exact decide_eq_true hi
  · simpa only [Nat.zero_add,List.reverse_nil,List.nil_append] using cap_val active.core active.ord active.low

theorem next (hi : limit (P L) (M L) ≤ d (P L) (M L)*(col L x).val*(best L)^2) :
    col L x ∈ pool L := by
  apply visit_sound (Extensions.digits_valid _ _) _ _ _ _
  · intro s t le h
    exact decide_eq_true ((of_decide_eq_true h).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ le)))
  · exact active.bad
  · exact decide_eq_true hi
  · simpa only [Nat.zero_add,List.reverse_nil,List.nil_append] using cap_val active.core active.ord active.low

end Active
end Order27.Tri
