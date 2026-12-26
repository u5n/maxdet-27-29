import Order27.DuoBinding
import Order27.DuoGate
import Order27.DuoChecked

/-! # The search certificate as a matrix theorem -/
namespace Order27.Duo
open Matrix
open Extensions (Ordinary Orbit OrdinaryMatrix)
open Four (OneDeletion)
open Forced (Core P M d form)
variable {L : List ℕ} {x y : Fin L.sum → ℚ} {o : Bool}

theorem transfer_pair (ok : ∀ k ∈ table, Good k)
    (c : Core L) (size : L.sum = 25) (cl : Clustered (model 6 L))
    (a : Ordinary x) (b : Ordinary y)
    (pd : (pair (model 6 L) x y 27 (edge o)).PosDef)
    (large : (4:ℚ)^26*second ≤ (pair (model 6 L) x y 27 (edge o)).det) :
    OneDeletion (pair (model 6 L) x y 27 (edge o)) ∨
      Orbit (pair (model 6 L) x y 27 (edge o)) defect2 := by
  obtain ⟨h,j,pos⟩ := pair_data c.pd pd
  have big : 16*(second:ℚ) ≤ (d (P L) (M L):ℚ) *
      score 27 (form L x x) (form L y y) (form L x y) (edge o) := by
    rw [pair_det c.pd] at large
    have eq := c.det
    rw [congrArg (fun n : ℕ => (4:ℚ)^n) size] at eq
    unfold form
    linarith only [large,congrArg (· * score 27 (q (model 6 L) x x) (q (model 6 L) y y)
      (q (model 6 L) x y) (edge o)) eq]
  have test := survey_sound survey25 L (size ▸ c.valid) size
  rw [List.reverse_nil,List.nil_append,audit] at test
  have u := check_sound test (Four.digits_valid (letters a b)) (gate_needed c a b h j big)
    (hit_of c a b h j pos big)
  obtain ⟨f,g⟩ := joint_digits a b
  rw [f,g] at u
  rcases u with l|r|k
  · exact .inl (via_first c cl a l y _)
  · exact .inl (via_second c cl b r x _)
  · exact ok _ (of_decide_eq_true k) x y a b rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

theorem canonical_two (p : High G) (ord : OrdinaryMatrix G) (two : TwoDeletion G) :
    ∃ (L : List ℕ) (x y : Fin L.sum → ℚ) (o : Bool), Core L ∧ L.sum = 25 ∧
      Clustered (model 6 L) ∧ Ordinary x ∧ Ordinary y ∧
        Orbit G (pair (model 6 L) x y 27 (edge o)) := by
  obtain ⟨i,j,ij,c⟩ := two
  have n := rest_card ij
  rw [p.size] at n
  obtain ⟨L,v,s,⟨e,perm⟩,_⟩ := clustered_model (h:=6) (by decide)
    (p.toRelax.core i j) c (by omega)
  have cl := (show Orbit (core G i j) (model 6 L) from ⟨e,perm⟩).clustered c
  let x := profile G i j i
  let y := profile G i j j
  have a : Ordinary x := fun k => ord k i k.property.1
  have b : Ordinary y := fun k => ord k j k.property.2
  have f : Orbit G (pair (core G i j) x y 27 (G i j)) := by
    refine ⟨twoEquiv ij,?_⟩
    exact two_block p.pd ij (p.diag i) (p.diag j)
  obtain ⟨o,h⟩ : ∃ o, G i j = edge o := by
    rcases ord i j ij with t|t
    · exact ⟨false,t⟩
    · exact ⟨true,t⟩
  rw [h] at f
  exact ⟨L,_,_,o,⟨by simpa only [s] using v,by omega⟩,by omega,cl,a.comp e,b.comp e,
    f.trans (pair_orbit x y _ e perm)⟩

theorem transfer (ok : ∀ k ∈ table, Good k) (p : High G) (ord : OrdinaryMatrix G)
    (two : TwoDeletion G) (large : (4:ℚ)^26*second ≤ G.det) :
    OneDeletion G ∨ Orbit G defect2 := by
  obtain ⟨_,_,_,_,c,size,cl,a,b,o⟩ := canonical_two p ord two
  rcases transfer_pair ok c size cl a b (o.relax p.toRelax).pd (large.trans_eq o.det) with h|h
  · exact .inl (transport o.symm h)
  · exact .inr (o.trans h)

end Order27.Duo
