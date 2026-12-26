import Global29.LocalLift
import Cover.Kernel

/-!
# Soundness of the order-29 local screen

An arbitrary actual Gram with a placed verified 27-row page must pass
each checked local test. The 28-row determinant supplied to the checker
is unscaled. Empty unit masks rule out the entire 27-row page, even
when the bounded scan would have returned the conservative answer.
-/
namespace Global29
open Exact Matrix Upper29 Global27
variable {s : Screen} {p : Page} {g : Raw} {X : Sq 29} {R : Set29}
    {w : Fin 27 → I} {j : I} {d : ℕ}

private theorem outside (size : R.card = 27) : ∃ j, j ∉ R := by
  have h : 0 < Rᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,size];decide
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h
  exact ⟨j,Finset.mem_compl.mp hj⟩

theorem locals {T : ℤ} (alg : p.Valid g 27 T) (c : Candidate (gram X) d)
    (place : Place (gram X) R (g.mat 27) w) (new : j ∉ R) :
    0 < p.D.toNat ∧ 0 < (vol (gram X) (insert j R)).toNat ∧
    ∀ C : Witt, pass C p (vol (gram X) (insert j R)).toNat := by
  let T := insert j R
  have size : T.card = 28 := by
    rw [show T=insert j R from rfl,Finset.card_insert_of_notMem new,place.card,Fintype.card_fin]
  have remain : 0 < Tᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,size];decide
  obtain ⟨k,hk⟩ := Finset.card_pos.mp remain
  have fresh : k ∉ insert j R := Finset.mem_compl.mp hk
  have all : insert k (insert j R) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem fresh,size,Fintype.card_fin])
  have pd := place.det.trans alg.det
  have pos : 0 < p.D := pd ▸ vol_pos c.pd R
  have pe := vol_pos c.pd (insert j R)
  refine ⟨by omega,by omega,?_⟩
  intro C
  have cert := diagonal_certificate C alg (place.sym c)
  have prev := Local.grow place c new cert
  have fin := Local.grow (Local.placed place new) c fresh prev
  have laid := Local.placed (Local.placed place new) fresh
  rw [all,vol_all,pd] at fin
  rw [all] at laid
  have res := Local.entire laid c fin
  have dd : (gram X).det.toNat = d^2 := by
    rw [c.square,← Nat.cast_pow,Int.toNat_natCast]
  have hp : 0 < d := by
    have := c.pd.det_pos
    by_contra! h
    rw [c.square,Nat.eq_zero_of_le_zero h] at this
    norm_num at this
  have pe' : 0 < (vol (gram X) (insert j R)).toNat := by omega
  rw [dd,C.scale pe' hp] at res
  exact res

theorem Screen.safe (ok : s.check p = true) (alg : p.Valid g 27 Upper29.Cover.goal)
    (c : Candidate (gram X) d) (place : Place (gram X) R (g.mat 27) w) (new : j ∉ R) :
    s.allow (vol (gram X) (insert j R)).toNat = true := by
  obtain ⟨pd,pe,all⟩ := locals alg c place new
  exact s.approved ok pd pe all

theorem Screen.alive (ok : s.check p = true) (alg : p.Valid g 27 Upper29.Cover.goal)
    (c : Candidate (gram X) d) (place : Place (gram X) R (g.mat 27) w) :
    s.dead = false := by
  obtain ⟨j,hj⟩ := outside (by rw [place.card,Fintype.card_fin])
  obtain ⟨pd,pe,all⟩ := locals alg c place hj
  exact s.not_dead ok pd pe all

#check Screen.safe
#print axioms Screen.safe
#check Screen.alive
#print axioms Screen.alive
end Global29
