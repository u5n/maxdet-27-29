import Order27.TriSchur
import Order27.TriColumns
import Order27.TriSearch

/-! # Exact overlap data for a triple of ordinary columns -/
namespace Order27.Tri
open Forced (P M z d form diff diff_sq)
variable {L : List ℕ} {x y u : Fin L.sum → ℚ} {o : Bool}

def actual (L : List ℕ) (x y : Fin L.sum → ℚ) (o : Bool) :=
  joinLink (P L) (M L) L (col L x) (col L y) (Four.digits L (Duo.code x y)) o

theorem actual_mem (a : Active L x) (b : Active L y) :
    (actual L x y o).data ∈ pairs L (col L x).xs (col L y).xs := by
  have h := pairs_mem (Four.digits_valid (Duo.letters a.ord b.ord))
  rw [(Duo.joint_digits a.ord b.ord).1,(Duo.joint_digits a.ord b.ord).2] at h
  exact h

def signed (e : Link) := (e.plus:ℚ)-e.minus

theorem sign_difference (a b : ℕ) :
    ((a-b:ℕ):ℚ)-((b-a:ℕ):ℚ) = (a:ℚ)-b := by
  rcases le_total a b with le|le
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,Nat.cast_sub le]; ring
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,Nat.cast_sub le]; ring

theorem actual_cast (a : Active L x) (b : Active L y) (o : Bool) :
    signed (actual L x y o) = 4*(z (P L) (M L):ℚ)*(Duo.edge o-form L x y) := by
  simp only [signed,actual,joinLink,sign_difference,col,column,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Duo.code_eq a.core a.ord b.ord,Duo.diag_eq a.core a.ord,Duo.diag_eq a.core b.ord]
  cases o <;> simp [Duo.edge,Duo.left,Duo.right] <;> ring

theorem sign_sq : ((actual L x y o).plus+(actual L x y o).minus:ℚ)^2 =
    (signed (actual L x y o))^2 := by
  simp only [signed,actual,joinLink,sign_difference]
  rw [← Nat.cast_add]
  exact diff_sq _ _

variable {A : Three} {i j : Fin 3}

structure Arc (A : Three) (i j : Fin 3) (x y : Column) (a : Link) : Prop where
  first : (x.val:ℚ) = A i i
  second : (y.val:ℚ) = A j j
  cross : signed a = A i j
  square : (a.plus+a.minus:ℚ)^2 = (signed a)^2

theorem arc_of {X : Panels L} {F : Three} (a : Active L (X.col i)) (b : Active L (X.col j))
    (diag : ∀ k, F k k = 27) (e : F i j = Duo.edge o) :
    Arc (scaled L X F) i j (col L (X.col i)) (col L (X.col j))
      (actual L (X.col i) (X.col j) o) := by
  refine ⟨?_,?_,?_,sign_sq⟩
  · rw [scaled_entry,diag,a.val_cast]
  · rw [scaled_entry,diag,b.val_cast]
  · rw [scaled_entry,e,actual_cast a b]

variable {v w q : Column} {a b c : Link} {p r : ℕ}

theorem Arc.minor_cast (h : Arc A i j v w a) (pd : A.PosDef) (ij : i ≠ j) :
    (minor v w a:ℚ) = pairMinor A i j := by
  have eq : (((a.plus+a.minus)^2:ℕ):ℚ) = (A i j)^2 := by
    rw [Nat.cast_pow,Nat.cast_add,h.square,h.cross]
  have t : (a.plus+a.minus)^2 ≤ v.val*w.val := by
    apply Nat.cast_le (α:=ℚ) |>.mp
    rw [eq,Nat.cast_mul,h.first,h.second]
    exact (sub_pos.mp (minor_pos pd ij)).le
  rw [minor,Nat.cast_sub t,eq,Nat.cast_mul,h.first,h.second,pairMinor]

theorem loss_cast (e : Arc A 0 1 v w a) (f : Arc A 0 2 v q b) (g : Arc A 1 2 w q c) :
    (loss v a b c:ℚ)^2 = (A 0 0*A 1 2-A 0 1*A 0 2)^2 := by
  rw [loss,diff_sq,← e.first,← e.cross,← f.cross,← g.cross]
  push_cast
  unfold signed
  ring

theorem not_small (pd : A.PosDef)
    (e : Arc A 0 1 v w a) (f : Arc A 0 2 v q b) (g : Arc A 1 2 w q c)
    (hi : (limit p r:ℚ) ≤ (d p r:ℚ)*A.det) :
    small p r v w q a b c = false := by
  rw [small,decide_eq_false_iff_not]
  intro lt
  have l : (d p r:ℚ)*minor v w a*minor v q b <
      (v.val:ℚ)*limit p r + d p r*(loss v a b c:ℚ)^2 := by exact_mod_cast lt
  rw [e.minor_cast pd (by decide),f.minor_cast pd (by decide),loss_cast e f g,e.first] at l
  linarith only [l,congrArg ((d p r:ℚ) * ·) (condense pd),
    mul_le_mul_of_nonneg_left hi (pd.diag_pos (i:=0)).le]

end Order27.Tri
