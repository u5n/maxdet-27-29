import Order27.DuoGlobal
import Order27.CheckedWalk

/-! # Consequences for integral Gram candidates and sign matrices

The one-deletion bound here uses only the square test and the rational
three-adic obstruction. The full sign-matrix classification for that
locus also uses the independent column certificates.
-/
namespace Order27.Four
open Extensions (Orbit)
variable {A : Exact.Sq 27} {k : ℕ}

def smallLabel (a : Record) :=
  decide (costTotal a.1 a.2 ≤ 96*prodPart 6 a.1*203166351360^2)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem small_labels : catalogue.all smallLabel = true := by decide +kernel

theorem one_candidate (c : Exact.Candidate A (2^26*k)) (one : OneDeletion (liftQ A)) :
    k ≤ 203166351360 := by
  by_cases big : 198087192576 ≤ k
  · obtain ⟨L,v,t,x,h,ord,o⟩ := sorted_presentation (candidate_high c big) one
    have g : RationalGram (face (model 6 L) x 27) := by
      obtain ⟨e,eq⟩ := o
      rw [← eq]
      exact (candidate_factor c).reindex e
    have d := o.det.symm.trans (candidate_det c)
    have mem := member_of_extension checked_walk v t h ord (o.relax (candidate_relax c)).pd g big d
    have u : costTotal L (digits L x) ≤ 96*prodPart 6 L*203166351360^2 :=
      of_decide_eq_true (List.all_eq_true.mp small_labels _ mem)
    rw [cost_square v t h big d] at u
    have p := prod_pos (h:=6) (by decide) L
    have bound := le_of_mul_le_mul_left u (by positivity)
    by_contra! l
    exact (by decide : ¬ 203166351361^2 ≤ 203166351360^2)
      ((Nat.pow_le_pow_left (Nat.succ_le_of_lt l) _).trans bound)
  · omega

end Order27.Four

namespace Order27.Duo

theorem candidate_cap {A : Exact.Sq 27} {k : ℕ} (c : Exact.Candidate A (2^26*k)) :
    k ≤ 203711811596 := by
  by_cases one : Four.OneDeletion (liftQ A)
  · exact (Four.one_candidate c one).trans (by decide)
  have cap := deep_bound (candidate_relax c) (Fintype.card_fin _) one
  rw [candidate_det c,cutoff] at cap
  have size : k^2 ≤ second := by exact_mod_cast le_of_mul_le_mul_left cap (by positivity)
  by_contra! gt
  exact (by decide : ¬ 203711811597^2 ≤ second)
    ((Nat.pow_le_pow_left (Nat.succ_le_of_lt gt) _).trans size)

theorem upper : Exact.Upper 27 (2^26*203711811596) :=
  upper_of_candidate candidate_cap

end Order27.Duo
