import Order27.PairSearch
import Order27.TriLinks

/-! # Coverage of the square sieve by the single-column lists -/
namespace Order27.PairBound
open Tri (Column Active third minor col actual)
open Forced (P M d z)
variable {L : List ℕ} {x y : Fin L.sum → ℚ} {k : ℕ}
variable {o : Bool} {table : List Tri.Label}

abbrev factor (L : List ℕ) := d (P L) (M L)
abbrev floorAt (L : List ℕ) := threshold (P L) (M L)
abbrev best (L : List ℕ) := peak (P L) (M L) L
abbrev pool (L : List ℕ) := viable (P L) (M L) (best L) L

theorem first (a : Active L x)
    (hi : floorAt L ≤ factor L*(col L x).val^2) : (col L x).val ≤ best L := by
  apply Tri.le_top
  apply Tri.visit_sound (Extensions.digits_valid _ _) _ _ _ _
  · intro s t le h
    exact decide_eq_true ((of_decide_eq_true h).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left le 2)))
  · exact a.bad
  · exact decide_eq_true hi
  · simpa only [Nat.zero_add,List.reverse_nil,List.nil_append] using
      Tri.cap_val a.core a.ord a.low

theorem second (a : Active L x)
    (hi : floorAt L ≤ factor L*(col L x).val*best L) : col L x ∈ pool L := by
  apply Tri.visit_sound (Extensions.digits_valid _ _) _ _ _ _
  · intro s t le h
    exact decide_eq_true ((of_decide_eq_true h).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ le)))
  · exact a.bad
  · exact decide_eq_true hi
  · simpa only [Nat.zero_add,List.reverse_nil,List.nil_append] using
      Tri.cap_val a.core a.ord a.low

theorem covered (a : Active L x) (b : Active L y)
    (h : floorAt L ≤ factor L*(col L x).val*(col L y).val) :
    (col L x).val ≤ best L := by
  rcases le_total (col L x).val (col L y).val with le|le
  · apply le.trans
    apply first b
    rw [sq,← Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))
  · apply first a
    rw [sq,← Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul_left _ le)

theorem pass_two (u : audit table L = true) (a : Active L x) (b : Active L y)
    (h : floorAt L ≤ factor L*(col L x).val*(col L y).val) :
    pairTest table (P L) (M L) L (col L x) (col L y) = true := by
  have g := h
  rw [Nat.mul_right_comm] at g
  have bx := covered a b h
  have by' := covered b a g
  have mx := second a (h.trans (Nat.mul_le_mul_left _ by'))
  have my := second b (g.trans (Nat.mul_le_mul_left _ bx))
  have hi : floorAt L ≤ factor L * (Tri.cap (P L) (M L) 0 0)^2 := by
    rw [sq,← Nat.mul_assoc]
    exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a.cap_zero) b.cap_zero)
  have pos := (a.pos.trans_le bx).ne'
  unfold audit at u
  dsimp only at u
  rw [ite_eq_right hi.not_gt,ite_eq_right pos] at u
  exact List.all_eq_true.mp (List.all_eq_true.mp u _ mx) _ my

theorem square_hit (u : audit table L = true) (a : Active L x) (b : Active L y)
    (big : third ≤ k^2)
    (eq : factor L * minor (col L x) (col L y) (actual L x y o) =
      scale (P L) (M L)*k^2) :
    (L,Four.digits L (Duo.code x y),o) ∈ table := by
  have l : floorAt L ≤ factor L * minor (col L x) (col L y) (actual L x y o) :=
    (Nat.mul_le_mul_left _ big).trans_eq eq.symm
  have t := l.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [← Nat.mul_assoc] at t
  have test := pair_sound (o:=o) (pass_two u a b t) (Tri.actual_mem a b (o:=o)) t
  have zpos := a.core.z_pos
  have z' : 0 < z (P L) (M L) := by exact_mod_cast zpos
  have h := blocked_of test (by unfold scale;positivity) big eq
  exact of_decide_eq_true h

end Order27.PairBound
