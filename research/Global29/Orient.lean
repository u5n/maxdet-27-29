import Global29.Pair

/-!
# A single orientation passing all the principal rank tests

The orientation can be chosen once for all tested subsets. In
particular it can be fixed before selecting or sorting any prefix.
-/
namespace Global29
open Exact Matrix Overlap

variable {X : Sq 29} {U V R : FSet} {P S : Mat}

def Wide (f : ℕ) : Prop := f=13 ∨ f=15

def Marked (X : Sq 29) (U : FSet) : Prop :=
  0 < surplus X U ∨ Anchor (defect X) U ∧
    (U.card = 14 ∧ 0 ≤ surplus X U ∨ Wide U.card ∧ -1 ≤ surplus X U)

theorem Wide.odd {f : ℕ} (w : Wide f) : Odd f := by
  rcases w with h|h <;> rw [h] <;> decide

theorem Wide.no {f : ℕ} (w : Wide f) : ¬ (f:ℤ) ∣ 27 := by
  rcases w with h|h <;> rw [h] <;> decide

theorem surplus_sum (s : Signs X) (U V : FSet) :
    surplus X U + surplus Xᵀ V + ((U.card:ℤ)-V.card)^2 ≤ 0 := by
  unfold surplus
  rw [defect_t]
  simpa only [defect,Int.cast_ofNat] using
    bound_joint s (show (0:ℤ)<28 by decide) U V

theorem Marked.at_least (a : Marked X U) : -1 ≤ surplus X U := by
  rcases a with hi|⟨_,⟨_,hi⟩|⟨_,hi⟩⟩ <;> omega

theorem Marked.nonpos (_a : Marked X U) (b : Marked Xᵀ V) (s : Signs X) :
    surplus X U ≤ 0 := by
  have c := surplus_sum s U V
  have h := b.at_least
  have sq := sq_nonneg ((U.card:ℤ)-V.card)
  by_contra! big
  have eq : ((U.card:ℤ)-V.card)^2=0 := by omega
  have size : (U.card:ℤ) = V.card := sub_eq_zero.mp (sq_eq_zero_iff.mp eq)
  unfold surplus ceiling at h c big
  rw [size] at big
  rw [size] at c
  ring_nf at c
  omega

theorem odd_mismatch (z : Data X U V P S) (w : Wide U.card)
    (a : Anchor (defect X) U) (h : -1 ≤ surplus X U)
    (v : V.card=14) (k : 0 ≤ surplus Xᵀ V) : False := by
  apply z.odd_gap h k w.odd a (by omega)
  rcases w with e|e <;> rw [e,v] <;> norm_num

theorem marked_pair (s : Signs X) (a : Marked X U) (b : Marked Xᵀ V) : False := by
  have fa := a.nonpos b s
  have fb : surplus Xᵀ V ≤ 0 :=
    b.nonpos (V:=U) (by rwa [transpose_transpose]) (fun i j => s j i)
  obtain ⟨P,t⟩ := getTrim (defect X) U
  obtain ⟨S,l⟩ := getTrim (defect Xᵀ) V
  have z : Data X U V P S := ⟨s,t,l⟩
  obtain ⟨ua,u⟩ := a.resolve_left (not_lt.mpr fa)
  obtain ⟨va,v⟩ := b.resolve_left (not_lt.mpr fb)
  rcases u with ⟨u,left⟩|⟨u,left⟩ <;> rcases v with ⟨v,right⟩|⟨v,right⟩
  · exact z.even_equal left right u v va
  · exact odd_mismatch z.flip v va right u (by rwa [transpose_transpose])
  · exact odd_mismatch z u ua left v right
  by_cases e : V.card=U.card
  · exact u.no (z.odd_equal left right u.odd ua va e)
  have h := surplus_sum s U V
  rcases u with x|x <;> rcases v with y|y <;> rw [x,y] at h <;> norm_num at h <;> omega

/-- Canonical restriction imposed on every prefix of the chosen side. -/
def Fits (X : Sq 29) : Prop :=
  ∀ R U : FSet, U ⊆ R → score (defect X) 28 U R ≤ 0 ∧
    (Anchor (defect X) U → 13 ≤ U.card → U.card ≤ 15 → score (defect X) 28 U R ≤ -2)

theorem of_unmarked (none : ∀ U : FSet, ¬ Marked X U) : Fits X := by
  intro R U sub
  have sym : (defect X)ᵀ=defect X := by simp [defect,delta]
  have bound : score (defect X) 28 U R ≤ surplus X U := score_bound sym (by decide) sub
  specialize none U
  refine ⟨bound.trans (not_lt.mp (fun h => none (.inl h))),?_⟩
  intro anch lo hi
  by_contra! bad
  apply none
  refine .inr ⟨anch,?_⟩
  by_cases sz : U.card=14
  · refine .inl ⟨sz,?_⟩
    unfold surplus ceiling at bound ⊢
    rw [sz] at bound ⊢
    norm_num at bound ⊢
    omega
  exact .inr ⟨by unfold Wide;omega,by omega⟩

theorem orient (s : Signs X) : Fits X ∨ Fits Xᵀ := by
  by_cases h : ∀ U, ¬ Marked X U
  · exact Or.inl (of_unmarked h)
  push Not at h
  obtain ⟨U,hu⟩ := h
  exact Or.inr (of_unmarked fun _ hv => marked_pair s hu hv)

/-- A width from 1 through 27 has positive rank-score slack
    at any anchored subset passing all the tests. -/
theorem Fits.strict (fit : Fits X) (sub : U ⊆ R) (a : Anchor (defect X) U)
    (lo : 1 < U.card) (hi : U.card < 27) :
    score (defect X) 28 U R ≤ -2 := by
  obtain ⟨h,k⟩ := fit R U sub
  by_cases m : 13 ≤ U.card ∧ U.card ≤ 15
  · exact k a m.1 m.2
  clear k
  unfold score at h ⊢
  generalize hx : U.card = f at *
  interval_cases f <;> norm_num at * <;> omega

#check orient
#check Fits.strict
#print axioms orient
#print axioms Fits.strict
end Global29
