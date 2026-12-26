import Lean.Util.CollectAxioms
import Catalogue29.Archive
import Panel25.Limit
import Pivot.Bridge
import Pivot.Checked
import Overlap.Consequences

/-!
# Exclusion of two 21-element classes at order 29

Already on one side, a normalized threshold matrix with a shifted
class of size at least 21 must have shifted rank at least five.
The joint rank inequality then excludes a second such class.
-/
namespace Pivot
open Exact Matrix Fibre Overlap Overlap.Cone Scalar
variable {X : Sq 29} {F T : Set29}

theorem large_rank (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hf : Class (gram X) 28 F) (big : 21 ≤ F.card) :
    5 ≤ rank29 X := by
  obtain ⟨P,sub,len⟩ := Finset.exists_subset_card_eq big
  obtain ⟨o,mem⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have t : Big X P o := ⟨s,n,high,fun i hi j hj => hf i (sub hi) j (sub hj),len,mem⟩
  have a := at_least_three s high
  by_contra! low
  have r : rank29 X = 3 ∨ rank29 X = 4 := by omega
  rcases r with r|r
  · apply third t r
    simpa only [List.all_eq_true] using checkedThree
  apply fourth t r
  simpa only [Scalar.line,List.all_eq_true] using checkedFour

theorem at_most (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T) :
    F.card ≤ 20 ∨ T.card ≤ 20 := by
  by_contra! bad
  have u := large_rank s n high hf bad.1
  have v := twenty_one s hf ht bad.1 bad.2
  omega

theorem mixed_bound (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (big : 21 ≤ F.card) (other : 0 < T.card) :
    28 * (F.card + T.card + 5) ≤ 868 + F.card * T.card := by
  have h := smaller s hf ht (show 0 < F.card by omega) other le_rfl le_rfl
  have q := large_rank s n high hf big
  unfold rank29 at q
  omega

theorem twenty_one_other (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (big : 21 ≤ F.card) : T.card ≤ 19 := by
  by_contra! bad
  obtain ⟨U,uf,cu⟩ := Finset.exists_subset_card_eq big
  obtain ⟨W,wt,cw⟩ := Finset.exists_subset_card_eq bad
  have a := odd_cost s (d:=28) (F:=U) (T:=W) (by decide)
    (by rw [cu]; exact ⟨10,rfl⟩) (Finset.card_pos.mp (by omega))
    (fun i hi j hj => hf i (uf hi) j (uf hj))
    (fun i hi j hj => ht i (wt hi) j (wt hj))
  rw [cu,cw] at a
  have b := large_rank s n high hf big
  unfold rank29 at b
  omega

theorem twenty_five_other (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs)
    (hf : Class (gram X) 28 F) (ht : Class (gram Xᵀ) 28 T)
    (big : 25 ≤ F.card) : T.card ≤ 8 := by
  by_contra! bad
  obtain ⟨U,uf,cu⟩ := Finset.exists_subset_card_eq big
  obtain ⟨W,wt,cw⟩ := Finset.exists_subset_card_eq bad
  have a := odd_cost (trans_sign s) (d:=28) (F:=W) (T:=U) (by decide)
    (by rw [cw]; exact ⟨4,rfl⟩) (Finset.card_pos.mp (by omega))
    (fun i hi j hj => ht i (wt hi) j (wt hj))
    (by rw [transpose_transpose];exact fun i hi j hj => hf i (uf hi) j (uf hj))
  rw [cu,cw] at a
  have b := large_rank s n high hf (by omega)
  have equal : rank29 X = rank29 Xᵀ := by
    have nz : X.det ≠ 0 := by intro e;rw [e] at high;exact absurd high (by decide)
    have d : (rat X).det ≠ 0 := by
      rw [← show (X.det:ℚ) = (rat X).det from (Int.castRingHom ℚ).map_det _]
      exact_mod_cast nz
    have e : delta (rat X) 28 * rat X = rat X * delta (rat X)ᵀ 28 := by
      simp only [delta,transpose_transpose,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    have r := congrArg Matrix.rank e
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ d,
      Matrix.rank_mul_eq_right_of_det_ne_zero _ _ d] at r
    unfold rank29
    have tr : rat Xᵀ = (rat X)ᵀ := rfl
    rw [← delta_rat,← delta_rat,tr]
    simpa only [Int.cast_ofNat] using r
  rw [equal] at b
  unfold rank29 at b
  omega

#check large_rank
#check at_most
#check mixed_bound
#print axioms large_rank
#print axioms at_most
#print axioms mixed_bound
#print axioms twenty_one_other
#print axioms twenty_five_other
end Pivot

/-!
# What would remain in a strict order-29 counterexample?

The interface fixes the orientation, integer window, minimum number
of shifted rows, panel limits, projection restrictions and absence
from the archived proposal list. A proof that this interface is
empty is still required to deduce unrestricted optimality.
-/
namespace Order29
open Matrix Exact Fibre Catalogue29

structure Residual (X : Sq 29) (k : ℕ) : Prop where
  signs : Signs X
  normal : Normal X
  exact_value : X.det.natAbs = 2^28*k
  lower : 320*7^12 < k
  upper : k < 7^15
  orientation : Smaller (gram X) (gram Xᵀ)
  missing : ¬ Represents archive (gram X)
  rows : 7 ≤ Six29.rowCount (gram X)
  cols : 7 ≤ Six29.rowCount (gram Xᵀ)
  panel : ∀ T, DoublePanel.Panel X T ∨ DoublePanel.Panel Xᵀ T → T.card ≤ 25
  punctured : ∀ T i, Panel25.Punctured X T i ∨ Panel25.Punctured Xᵀ T i → T.card ≤ 24
  multiplicity : ∀ F, Class (gram X) 28 F → F.card ≤ 20
  opposite : ∀ F T, Class (gram X) 28 F → Class (gram Xᵀ) 28 T →
    20 ≤ F.card → T.card ≤ 20
  discrete : ∀ F, Class (gram X) 28 F → 19 ≤ F.card →
    ∃ q : ℕ, 321 ≤ q ∧ q < 343 ∧ k = q*7^12
  paired : Match (gram X) (gram Xᵀ) X.det.natAbs
  pairedTranspose : Match (gram Xᵀ) (gram X) X.det.natAbs
  safe : Safe (gram X) X.det.natAbs
  safeTranspose : Safe (gram Xᵀ) X.det.natAbs

theorem reduce {X : Sq 29} (s : Signs X) (n : Normal X)
    (big : 1188957517256767569920 < X.det.natAbs)
    (orient : Smaller (gram X) (gram Xᵀ)) : ∃ k, Residual X k := by
  obtain ⟨k,eq,lo,hi⟩ := Upper29.above_record s big
  obtain ⟨r,c⟩ := Six29.beyond s n big
  have nz : X.det ≠ 0 := by intro e;simp [e] at big
  refine ⟨k,s,n,eq,lo,hi,orient,archive_rejected.reordered s orient,r,c,
    fun _ => Panel26.at_most s big.le,fun _ _ => Panel25.at_most s big.le,?_,?_,?_,
    match_actual s,?_,actual_safe s nz,?_⟩
  · intro F hf
    obtain ⟨T,ht,le⟩ := orient F hf
    rcases Pivot.at_most s n big.le hf ht with h|h
    · exact h
    exact le.trans h
  · intro F T hf ht large
    by_contra! larger
    have h := Pivot.twenty_one_other (trans_sign s) (trans_normal n)
      (by rw [det_transpose];exact big.le) ht (T:=F) (by rw [transpose_transpose];exact hf) larger
    omega
  · intro F hf large
    obtain ⟨T,ht,le⟩ := orient F hf
    have b := Overlap.nineteen s hf ht large (large.trans le)
    obtain ⟨q,_,small,value⟩ := Overlap.list_twenty_three s b big.le
    refine ⟨q,?_,small,?_⟩ <;> omega
  · simpa only [transpose_transpose,det_transpose] using match_actual (trans_sign s)
  simpa only [det_transpose] using actual_safe (trans_sign s) (by rwa [det_transpose])

theorem optimal_if_empty
    (empty : ¬ ∃ (X : Sq 29) (k : ℕ), Residual X k) :
    Optimal 29 1188957517256767569920 := by
  apply Catalogue29.optimal_if_covered
  intro X s n h orient
  exact (empty ⟨X,reduce s n h orient⟩).elim

theorem optimal_iff_empty :
    Optimal 29 1188957517256767569920 ↔ ¬ ∃ (X : Sq 29) (k : ℕ), Residual X k := by
  refine ⟨?_,optimal_if_empty⟩
  rintro h ⟨X,k,t⟩
  have v := h.2 X t.signs
  have u := t.lower
  rw [t.exact_value] at v
  omega

#check optimal_if_empty
#check optimal_iff_empty
#print axioms optimal_if_empty
#print axioms optimal_iff_empty
end Order29

/-! Compare the complete type with the intended optimum. -/
#check Upper29.global
#print axioms Upper29.global
#check Pivot.twenty_one_other
#check Pivot.twenty_five_other
#print Order29.Residual
open Lean Meta
set_option maxHeartbeats 100000000 in
run_meta do
  let name := ``Order29.optimal_if_empty
  let decl ← getConstInfo name
  let target := mkApp2 (mkConst ``Exact.Optimal) (mkNatLit 29) (mkNatLit 1188957517256767569920)
  let raw ← isDefEq decl.type target
  let clean := (← Lean.collectAxioms name).all fun x =>
    [``propext, ``Classical.choice, ``Quot.sound].contains x
  let (n,body) ← forallTelescope decl.type fun bs body => do
    return (bs.size, ← isDefEq body target)
  IO.println s!"{name} target=29 optimalType={raw} standardAxioms={clean} binders={n} bodyOptimal={body}"
  unless !raw && clean && n == 1 && body do
    throwError "unexpected conditional theorem"
