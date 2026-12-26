import Global29.RankBridge
import Global29.RankSlice
import Cover.Walk

/-!
# Soundness of the rank-only reduction between exact layers

This reduction uses the Fits orientation, independently of the
Smaller orientation in the price test.
-/
namespace Global29
open Exact Matrix Upper29 Upper29.Cover

variable {r d i j a b : ℕ} {src dst : Layer} {v : RankCert}
    {X : Sq 29} {R : FSet} {w : Fin r → I}

theorem RankCert.reject (ok : v.check r (src.get i) = true)
    (c : Candidate (gram X) d) (fit : Fits X)
    (h : Presented (gram X) R (src.get i) w) : False := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  exact Mark.impossible ok.2 fit (h.place c ok.1.1 ok.1.2)

def Retain (src dst : Layer) (r i a : ℕ) : Prop :=
  ∀ k, i ≤ k → k < i+a → ∀ {d : ℕ} {X : Sq 29} {R : FSet} {w : Fin r → I},
    Candidate (gram X) d → Fits X → Presented (gram X) R (src.get k) w →
    In dst r (gram X) R

theorem Retain.merge (first : Retain src dst r i a) (next : Retain src dst r (i+a) b) :
    Retain src dst r i (a+b) := by
  intro k left right
  rcases lt_or_ge k (i+a) with e|e
  · exact first k left e
  exact next k e (by omega)

theorem rank_slice {xs : List (Option RankCert)}
    (ok : rankSlice src dst r i j a xs = true) : Retain src dst r i a := by
  induction a generalizing i j xs with
  | zero => intro k left right;omega
  | succ a ih =>
    cases xs with
    | nil => simp [rankSlice] at ok
    | cons v tail =>
      intro k left right d X R w c fit place
      cases v with
      | some v =>
        rw [rankSlice,Bool.and_eq_true] at ok
        by_cases e : i=k
        · subst k
          exact False.elim (RankCert.reject ok.1 c fit place)
        exact ih ok.2 k (by omega) (by omega) c fit place
      | none =>
        simp only [rankSlice,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        by_cases e : i=k
        · subst k
          rw [ok.1.2] at place
          exact ⟨j,ok.1.1,w,place⟩
        exact ih ok.2 k (by omega) (by omega) c fit place

theorem Retain.full (all : Retain src dst r 0 src.size)
    (c : Candidate (gram X) d) (fit : Fits X)
    (place : In src r (gram X) R) : In dst r (gram X) R := by
  obtain ⟨i,lt,w,h⟩ := place
  exact all _ (Nat.zero_le _) (by simpa) c fit h

#check Retain.full
#print axioms rank_slice
end Global29
