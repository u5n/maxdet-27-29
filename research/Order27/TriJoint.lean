import Order27.Repair
import Order27.TriLinks
import Order27.TriPool

/-! # Applying the triple test to positive definite corners -/
namespace Order27.Tri
open Matrix
open Forced (P M d Core)
open Extensions (Orbit OrdinaryMatrix)
variable {L : List ℕ} {X : Panels L} {F : Three} {table : List Label}

def Fits (L : List ℕ) (X : Panels L) (F : Three) :=
  L = shape ∧ Extensions.digits L (X.col 0) = west ∧
    Extensions.digits L (X.col 1) = middle ∧ Extensions.digits L (X.col 2) = east ∧
    F 0 1 = -1 ∧ F 0 2 = -1 ∧ F 1 2 = -1

def Clean (table : List Label) (X : Panels L) (F : Three) :=
  ∀ i j, i ≠ j → ∀ o, F i j = Duo.edge o →
    blocked table L (actual L (X.col i) (X.col j) o) = false

theorem raw_large (a : ∀ i, Active L (X.col i))
    (diag : ∀ i, F i i = 27) (pd : (scaled L X F).PosDef)
    (hi : (needed L:ℚ) ≤ (mult L:ℚ)*(scaled L X F).det) :
    needed L ≤ mult L * (col L (X.col 0)).val * (col L (X.col 1)).val *
      (col L (X.col 2)).val := by
  apply Nat.cast_le (α:=ℚ) |>.mp
  have t := hi.trans (mul_le_mul_of_nonneg_left (cap3 pd) (Nat.cast_nonneg _))
  simp only [Nat.cast_mul,(a _).val_cast]
  simpa only [scaled_entry,diag,← mul_assoc] using t

theorem hit {i j k : Fin 3} {o : Bool} (ij : i ≠ j)
    (a : ∀ i, Active L (X.col i)) (diag : ∀ i, F i i = 27)
    (eq : F i j = Duo.edge o)
    (pd : (scaled L X F).PosDef)
    (hi : (needed L:ℚ) ≤ (mult L:ℚ)*(scaled L X F).det)
    (cap : (scaled L X F).det ≤ pairMinor (scaled L X F) i j * scaled L X F k k)
    (maxi : (col L (X.col k)).val ≤ best L) :
    actual L (X.col i) (X.col j) o ∈
      links (P L) (M L) (best L) L (col L (X.col i)) (col L (X.col j)) := by
  apply link_mem (actual_mem (a i) (a j) (o:=o))
  have h := arc_of (a i) (a j) diag eq
  have b : scaled L X F k k ≤ (best L:ℚ) := by
    rw [scaled_entry,diag,← (a k).val_cast]
    exact_mod_cast maxi
  have le := hi.trans (mul_le_mul_of_nonneg_left (cap.trans
    (mul_le_mul_of_nonneg_left b (minor_pos pd ij).le)) (Nat.cast_nonneg _))
  rw [← h.minor_cast pd ij,← mul_assoc] at le
  exact_mod_cast le

theorem fits_of_test (u : audit table L = true) (a : ∀ i, Active L (X.col i))
    (diag : ∀ i, F i i = 27) (ord : OrdinaryMatrix F)
    (clean : Clean table X F) (pd : (scaled L X F).PosDef)
    (hi : (needed L:ℚ) ≤ (mult L:ℚ)*(scaled L X F).det)
    (ordered : Ordered (pool L) (col L (X.col 0)) (col L (X.col 1)) (col L (X.col 2))) :
    Fits L X F := by
  have letters (i j) (h : i ≠ j) : ∃ o, F i j = Duo.edge o := by
    rcases ord i j h with t|t
    · exact ⟨false,t⟩
    · exact ⟨true,t⟩
  obtain ⟨x,hx⟩ := letters 0 1 (by decide)
  obtain ⟨y,hy⟩ := letters 0 2 (by decide)
  obtain ⟨z,hz⟩ := letters 1 2 (by decide)
  have large := raw_large a diag pd hi
  obtain ⟨t,maxi,_⟩ := raw_test u a large
  have hs := test_sound t ordered large
    (hit (by decide) a diag hx pd hi (cap01 pd) (maxi 2))
    (hit (by decide) a diag hy pd hi (cap02 pd) (maxi 1))
    (hit (by decide) a diag hz pd hi (cap12 pd) (maxi 0))
  have m := not_small pd (arc_of (a 0) (a 1) diag hx) (arc_of (a 0) (a 2) diag hy)
    (arc_of (a 1) (a 2) diag hz) hi
  simp only [triple,m,clean 0 1 (by decide) x hx,clean 0 2 (by decide) y hy,
    clean 1 2 (by decide) z hz,Bool.false_or,Bool.or_false,rigid,decide_eq_true_eq] at hs
  obtain ⟨s,u0,u1,u2,o0,o1,o2⟩ := hs
  change x = false at o0
  change y = false at o1
  change z = false at o2
  subst x y z
  exact ⟨s,u0,u1,u2,hx,hy,hz⟩

end Order27.Tri
