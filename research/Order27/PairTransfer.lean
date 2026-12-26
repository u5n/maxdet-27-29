import Order27.PairPool
import Order27.PairBindings
import Order27.DuoTransfer

/-! # The order-25 sieve as an exclusion for sign matrices -/
namespace Order27.PairBound
open Matrix
open Forced (Core P M d z form)
open Extensions (Ordinary OrdinaryMatrix Orbit)
open Tri (Active third minor actual col)
open Duo (edge TwoDeletion)
open Four (OneDeletion)
variable {L : List ℕ} {x y : Fin L.sum → ℚ} {o : Bool} {k : ℕ}

theorem minor_size :
    factor L * minor (col L x) (col L y) (actual L x y o) =
    Duo.sizeAt (P L) (M L) (Duo.X L x) (Duo.X L y) (Duo.C L x y) o := by
  have eq (a b : ℕ) : 4*a*(4*b) = 16*a*b := by ring
  change factor L *
    (4*(27*z (P L) (M L)-Duo.X L x) * (4*(27*z (P L) (M L)-Duo.X L y)) -
    Duo.square (P L) (M L) (Duo.X L x) (Duo.X L y) (Duo.C L x y) o) = _
  rw [eq]
  rfl

theorem exact_score (c : Core L) (size : L.sum = 25) (a : Ordinary x) (b : Ordinary y)
    (pd : (pair (model 6 L) x y 27 (edge o)).PosDef)
    (eq : (pair (model 6 L) x y 27 (edge o)).det = (4:ℚ)^26 * (k:ℚ)^2) :
    factor L * minor (col L x) (col L y) (actual L x y o) = scale (P L) (M L)*k^2 := by
  obtain ⟨h,j,pos⟩ := pair_data c.pd pd
  have g : 16*(k:ℚ)^2 = (d (P L) (M L):ℚ) *
      score 27 (form L x x) (form L y y) (form L x y) (edge o) := by
    rw [pair_det c.pd] at eq
    have t := c.det
    rw [congrArg (fun n : ℕ => (4:ℚ)^n) size] at t
    unfold form
    linarith only [eq,congrArg (· * score 27 (q (model 6 L) x x) (q (model 6 L) y y)
      (q (model 6 L) x y) (edge o)) t]
  apply Nat.cast_injective (R:=ℚ)
  rw [minor_size,Duo.size_eq c a b h j pos,scale]
  push_cast
  linarith only [congrArg ((z (P L) (M L):ℚ)^2 * ·) g]

variable {X : Exact.Sq 27} {table : List Tri.Label}

theorem transfer_pair (u : audit table L = true) (ok : ∀ k ∈ table, Excluded k)
    (c : Core L) (size : L.sum = 25) (cl : Clustered (model 6 L))
    (a : Ordinary x) (b : Ordinary y)
    (p : High (liftQ (Exact.gram X))) (s : Exact.Signs X)
    (orb : Orbit (liftQ (Exact.gram X)) (pair (model 6 L) x y 27 (edge o)))
    (eq : (liftQ (Exact.gram X)).det = (4:ℚ)^26*(k:ℚ)^2) (big : third ≤ k^2) :
    OneDeletion (liftQ (Exact.gram X)) := by
  by_cases l : Extensions.simple L (Extensions.digits L x) = true
  · exact Duo.transport orb.symm (Duo.via_first c cl a l y _)
  by_cases r : Extensions.simple L (Extensions.digits L y) = true
  · exact Duo.transport orb.symm (Duo.via_second c cl b r x _)
  have pd := (orb.relax p.toRelax).pd
  obtain ⟨h,j,_⟩ := pair_data c.pd pd
  have ax : Active L x := ⟨c,a,h,Bool.eq_false_iff.mpr l⟩
  have by' : Active L y := ⟨c,b,j,Bool.eq_false_iff.mpr r⟩
  have v := square_hit u ax by' big (exact_score c size a b pd (orb.det.symm.trans eq))
  exact (ok _ v x y a b rfl s orb).elim

theorem transfer (all : survey table 51 25 25 [] = true) (ok : ∀ k ∈ table, Excluded k)
    (s : Exact.Signs X) (p : High (liftQ (Exact.gram X)))
    (ord : OrdinaryMatrix (liftQ (Exact.gram X))) (two : TwoDeletion (liftQ (Exact.gram X)))
    (eq : (liftQ (Exact.gram X)).det = (4:ℚ)^26*(k:ℚ)^2) (big : third ≤ k^2) :
    OneDeletion (liftQ (Exact.gram X)) := by
  obtain ⟨L,x,y,o,c,size,cl,a,b,orb⟩ := Duo.canonical_two p ord two
  have u := survey_sound all L (size ▸ c.valid) size
  rw [List.reverse_nil,List.nil_append] at u
  exact transfer_pair u ok c size cl a b p s orb eq big

end Order27.PairBound
