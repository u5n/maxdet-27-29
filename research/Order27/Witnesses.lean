import Order27.Single

/-! # Attaining each prescribed-entry maximum in the relaxation

The linear systems below give exact rational certificates for three
inverse columns. They do not assert that a maximizing relaxation is
a Gram matrix of a sign matrix.
-/
namespace Order27.Forced
open Matrix
open Extensions (Ordinary)
variable {L : List ℕ} {x y : Fin L.sum → ℚ} {t : ℚ} {s : ℕ}

def negList := [5,4,4,4,4,4]
def posList := [5,5,4,4,4,3]

def x5 (i : Fin negList.sum) : ℚ := if 17 ≤ i.val ∧ i.val < 21 then 3 else -1
def y5 (i : Fin negList.sum) : ℚ := if 21 ≤ i.val then 3 else -1
def x7 (i : Fin posList.sum) : ℚ := if 22 ≤ i.val then 3 else -1

def dual5 (x : Fin negList.sum → ℚ) (i : Fin negList.sum) : ℚ :=
  if i.val < 5 then -3/85 else if x i = 3 then 26/425 else -33/850

def dual7 (i : Fin posList.sum) : ℚ :=
  if i.val < 10 then -10/257 else if i.val < 22 then -11/257 else 49/771

theorem neg_core : Core negList := ⟨by decide,by decide⟩
theorem pos_core : Core posList := ⟨by decide,by decide⟩

set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

theorem x5_eq : (model 6 negList) *ᵥ dual5 x5 = x5 := by decide +kernel
theorem y5_eq : (model 6 negList) *ᵥ dual5 y5 = y5 := by decide +kernel
theorem x7_eq : (model 6 posList) *ᵥ dual7 = x7 := by decide +kernel

theorem neg_data : form negList x5 x5 = 651/425 ∧ form negList y5 y5 = 651/425 ∧
    form negList x5 y5 = -29/425 := by
  unfold form q
  rw [solution_unique neg_core.pd x5_eq,solution_unique neg_core.pd y5_eq]
  decide +kernel

theorem pos_data : form posList x7 x7 = 379/257 := by
  unfold form q
  rw [solution_unique pos_core.pd x7_eq]
  decide +kernel

def Attained (t : ℚ) (s : ℕ) :=
  ∃ G : Mat (Fin 27), Relax 27 G ∧ G.det = (4:ℚ)^26 * s ∧ ∃ i j, i ≠ j ∧ G i j = t

theorem attain (c : Core L) (size : L.sum = 25) (hx : Ordinary x) (hy : Ordinary y)
    (ht : Residue t) (hs : 0 < s) (a : form L x x < 27)
    (eq : (d (P L) (M L):ℚ) * score 27 (form L x x) (form L y y) (form L x y) t = 16*s) :
    Attained t s := by
  let G := pair (model 6 L) x y 27 t
  have r : Relax 27 (model 6 L) := (realization (h:=6) (by decide) c.valid c.small).1
  have pos : 0 < score 27 (form L x x) (form L y y) (form L x y) t :=
    pos_of_mul_pos_right (eq.trans_gt (by positivity)) c.d_pos.le
  have letters (z : Fin L.sum → ℚ) (h : Ordinary z) (k) : Residue (z k) := by
    rcases h k with e|e
    · rw [e];exact minus_one
    · rw [e];exact three
  have good : Relax 27 G := relax_pair r (letters x hx) (letters y hy) ht (pair_pd c.pd a pos)
  let e : Fin 27 ≃ Fin L.sum ⊕ Fin 2 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,size])
  refine ⟨G.submatrix e e,good.restrict e.injective,?_,e.symm (.inr 0),e.symm (.inr 1),
    e.symm.injective.ne (by simp),?_⟩
  · rw [det_submatrix_equiv_self]
    unfold G
    rw [pair_det c.pd]
    have h := c.det
    rw [congrArg (fun n : ℕ => (4:ℚ)^n) size] at h
    unfold form at eq
    linarith only [eq,congrArg (· * score 27 (q (model 6 L) x x)
      (q (model 6 L) y y) (q (model 6 L) x y) t) h]
  · rw [submatrix_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl

theorem neg_attained : Attained (-5) negMax := by
  have a : Ordinary x5 := by unfold Ordinary;decide +kernel
  have b : Ordinary y5 := by unfold Ordinary;decide +kernel
  apply attain neg_core (by decide) a b ⟨-5,by norm_num,by decide⟩ (by decide)
  · rw [neg_data.1]
    norm_num
  · rw [neg_data.1,neg_data.2.1,neg_data.2.2]
    decide +kernel

theorem pos_attained : Attained 7 posMax := by
  have a : Ordinary x7 := by unfold Ordinary;decide +kernel
  apply attain pos_core (by decide) a a ⟨7,by norm_num,by decide⟩ (by decide)
  · rw [pos_data]
    norm_num
  · rw [pos_data]
    decide +kernel

end Order27.Forced

namespace Order27
open Forced

/-- Exact maximum over the relaxation with a prescribed −5 or 7. -/
theorem exceptional_extremum {t : ℚ} (e : t = -5 ∨ t = 7) :
    (∀ G : Mat (Fin 27), Relax 27 G → (∃ i j, i ≠ j ∧ G i j = t) →
      G.det ≤ (4:ℚ)^26 * maximumFor t) ∧ Attained t (maximumFor t) := by
  constructor
  · rintro G r ⟨i,j,ij,eq⟩
    rw [← eq] at e ⊢
    exact r.exception_bound (Fintype.card_fin _) ij e
  · rcases e with rfl|rfl
    · exact neg_attained
    · exact pos_attained

end Order27
