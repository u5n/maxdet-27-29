import Global29.ShortSeven
import Global29.ShortTree
import Cover.Words

/-!
# A necessary condition on any 28-row extension of a placed core

No maximality or minimization of a coordinate is assumed. The represented
old matrix, the 28th row of inner products and the two exact determinants
suffice for the check. A zero hint retains the entry unconditionally.
-/
namespace Global29.Short
open Matrix Exact Upper29 Upper29.Cover Upper29.Cover.Ends Upper29.Cover.Sprint
set_option maxHeartbeats 1200000

variable {X : Sq 29} {g : Raw} {R : Set29} {j : I} {w : Fin 27 → I}
    {b : Input} {d : ℕ}

private theorem divisor (s : Signs X) (place : Place (gram X) R (g.mat 27) w)
    {k : I} (out : k∉R) (i : I) : (scale g:ℤ) ∣ X.adjugate i k := by
  have a : (2:ℤ)^27∣X.adjugate i k := sign_adj (n:=28) s i k
  have b := cofactor_seven place out i
  have cop : IsCoprime ((2:ℤ)^27) ((7:ℤ)^((26-(units g).length)/2)) :=
    (lift_coprime (a:=2) (b:=7) (by decide)).pow_left.pow_right
  rw [scale,Nat.cast_mul,Nat.cast_pow]
  exact cop.mul_dvd a b

private theorem tagged (h : Page.Cap g b 27) : edge (tag b 27)=values b 27 := by
  funext i
  rw [edge,values,digit,Ends.read h (show 26-i.val<27 by omega) le_rfl,
    show 27-1-(26-i.val)=i.val by omega,(digit_spec h i.isLt).1]
  ring

theorem alive (s : Signs X) (c : Candidate (gram X) d) (new : j∉R)
    (place : Place (gram X) R (g.mat 27) w) (h : Page.Cap g b 27)
    (x : Upper29.row (gram X) w j = values b 27) (hint : ℕ) :
    drop g (vol (gram X) R).toNat (vol (gram X) (insert j R)).toNat (tag b 27) hint ≠ true := by
  let S := insert j R
  have size : R.card=27 := by simpa using place.card
  have num : S.card=28 := by rw [show S=insert j R from rfl,Finset.card_insert_of_notMem new,size]
  have pos : 0<Sᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,num];decide
  obtain ⟨k,hk⟩ := Finset.card_pos.mp pos
  have out := Finset.mem_compl.mp hk
  have full : insert k S=Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem out,num,Fintype.card_fin])
  have old : k∉R := fun a => out (Finset.mem_insert_of_mem a)
  choose U u using divisor s place old
  have n : scale g ≠ 0 := by unfold scale;positivity
  obtain ⟨H⟩ := ambient s c place new out full n u
  rw [x,← tagged h] at H
  exact no_drop H (place.sym c) hint

#check alive
#print axioms alive
end Global29.Short
