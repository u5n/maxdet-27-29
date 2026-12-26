import Global29.Dual
import Global29.Mass
import Global29.Slice
import Cover.Walk

/-!
# Soundness of prefix rejection and streaming table reduction

Only the orientation and the explicit local bound on the prefixes are
needed in addition to the sign and candidate hypotheses.
-/
namespace Global29
open Exact Matrix Upper29 Upper29.Cover

variable {r d i j a b : ℕ} {src dst : Layer} {v : Cert}
    {X : Sq 29} {R : FSet} {w : Fin r → I}

theorem Cert.rejected (ok : v.check src r i = true)
    (s : Signs X) (c : Candidate (gram X) d)
    (sm : Catalogue29.Smaller (gram X) (gram Xᵀ)) (limit : Limit (gram X) R)
    (h : Presented (gram X) R (src.get i) w) : (gram X).det ≤ goal := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fp,size⟩,bl⟩,small⟩,key⟩,tri⟩,probe⟩,pins⟩,sound⟩ := ok
  have place := h.place c small key
  have det := place.det.trans (determinant bl size tri)
  have cap := cap_from_dual place c limit bl size probe
  obtain ⟨U,us,uc,pin⟩ := pin_set place fp bl size pins
  obtain ⟨F,M,fs,rem,fc,mc,iso,mass⟩ := panel place c bl size
  rw [← fc] at mass
  apply reject s c sm us pin iso fs rem mass _ cap
  rw [uc,fc,mc,det,Finset.card_compl,place.card,Fintype.card_fin,Fintype.card_fin]
  exact Rates.verified sound

/-- All original entries in a half-open interval can be replaced. -/
def Reduce (src dst : Layer) (r i a : ℕ) : Prop :=
  ∀ k, i ≤ k → k < i+a → ∀ {d : ℕ} {X : Sq 29} {R : FSet} {w : Fin r → I},
    Signs X → Candidate (gram X) d → Catalogue29.Smaller (gram X) (gram Xᵀ) →
    Limit (gram X) R → goal < (gram X).det → Presented (gram X) R (src.get k) w →
    In dst r (gram X) R

theorem Reduce.merge (first : Reduce src dst r i a) (next : Reduce src dst r (i+a) b) :
    Reduce src dst r i (a+b) := by
  intro k left right
  rcases lt_or_ge k (i+a) with e|e
  · exact first k left e
  exact next k e (by omega)

theorem reduce_slice {xs : List (Option Cert)}
    (ok : slice src dst r i j a xs = true) : Reduce src dst r i a := by
  induction a generalizing i j xs with
  | zero => intro k left right;omega
  | succ a ih =>
    cases xs with
    | nil => simp [slice] at ok
    | cons v tail =>
      intro k left right d X R w s c sm limit high place
      cases v with
      | some v =>
        rw [slice,Bool.and_eq_true] at ok
        by_cases e : i=k
        · subst k
          exact False.elim ((not_le.mpr high) (Cert.rejected ok.1 s c sm limit place))
        exact ih ok.2 k (by omega) (by omega) s c sm limit high place
      | none =>
        simp only [slice,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        by_cases e : i=k
        · subst k
          rw [ok.1.2] at place
          exact ⟨j,ok.1.1,w,place⟩
        exact ih ok.2 k (by omega) (by omega) s c sm limit high place

theorem Reduce.full (all : Reduce src dst r 0 src.size)
    (s : Signs X) (c : Candidate (gram X) d)
    (sm : Catalogue29.Smaller (gram X) (gram Xᵀ)) (limit : Limit (gram X) R)
    (high : goal < (gram X).det) (place : In src r (gram X) R) : In dst r (gram X) R := by
  obtain ⟨i,lt,w,h⟩ := place
  exact all _ (Nat.zero_le _) (by simpa) s c sm limit high h

theorem Reduce.on_path (all : Reduce src dst r 0 src.size) (coverage : Covers r src)
    (s : Signs X) (c : Candidate (gram X) d)
    (sm : Catalogue29.Smaller (gram X) (gram Xᵀ)) (limit : Limit (gram X) R)
    (high : goal < (gram X).det) (path : Reach (gram X) goal R) (size : R.card = r) :
    In dst r (gram X) R :=
  all.full s c sm limit high (coverage c path size)

#check Cert.rejected
#check Reduce.on_path
#print axioms reduce_slice
end Global29
