import Cover.Transition
import Global29.Jacobi
import Global29.Branch

/-! Both filters used to contract the registry are necessary conditions. -/
namespace Upper29.Cover.Ends
open Exact Matrix Sprint Global29

variable {s : Sheet} {a : Trim} {X : Sq 29} {R : FSet} {i j : I}

theorem Trim.window (ok : a.ok s = true) (p : Potential X) (cert : Certified s)
    (w : Window s (gram X) R i j) :
    (s.page.D.toNat:ℤ) = vol (gram X) R ∧ Window (a.next s) (gram X) R i j := by
  obtain ⟨ch⟩ := w.2.2.2.2.2.2.2
  have e : (s.page.D.toNat:ℤ) = vol (gram X) R := by
    rw [← ch.place.det.trans cert.valid.det,Int.toNat_of_nonneg (vol_pos p.cand.pd R).le]
  have eq : s.page.D.toNat = (vol (gram X) R).toNat := by
    rw [← e,Int.toNat_natCast]
  have small : R.card=27 := by simpa using ch.place.card
  have branch := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨old,second⟩ := ch.independent p.cand
  refine ⟨e,Trim.transfer ok w e ch ⟨?_,?_⟩ ⟨?_,?_⟩⟩
  · rw [ch.wordX]
    exact Branch.safe branch p.fit w.2.1 ch.place ch.first ch.rowX
  · rw [eq,show s.reg.val ch.k=(vol (gram X) (insert i R)).toNat by
      rw [← ch.determinantX,Int.toNat_natCast]]
    exact Jacobi.alive p.cand i w.2.1 small
  · rw [ch.wordY]
    exact Branch.safe branch p.fit w.2.2.1 old ch.second second
  rw [eq,show s.reg.val ch.l=(vol (gram X) (insert j R)).toNat by
    rw [← ch.determinantY,Int.toNat_natCast]]
  exact Jacobi.alive p.cand j w.2.2.1 small

theorem Trim.noSlot {k : ℕ} (ok : a.ok s = true) (none : a.size=0) :
    Closed (k,s) := by
  rintro X p ⟨cert,R,i,j,_,w⟩
  exact Trim.empty none (Trim.window ok p cert w).2

end Upper29.Cover.Ends
