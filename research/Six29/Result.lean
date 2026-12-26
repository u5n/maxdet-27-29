import Six29.Funnel
import Six29.Dispatch
import Six29.Checked
import Types29.Result

/-!
# No six-class Gram at the Solomon threshold

This is a one-sided classification. It requires neither an archive
membership hypothesis nor a condition on the other Gram.
-/
namespace Six29
open Exact Matrix
variable {X : Sq 29}

theorem no_six (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs)
    (six : rowCount (gram X) = 6) : False := by
  obtain ⟨_,_,t⟩ := frame s n (by omega) six.le
  obtain ⟨f,C,h,ord⟩ := t.minimize
  have k := h.known_mem high six.ge ord Scalar.tested
  exact reject_all _ k (h.to_case rfl rfl)

def Few (X : Sq 29) := rowCount (gram X) ≤ 6 ∨ rowCount (gram Xᵀ) ≤ 6

theorem reduce (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) (small : Few X) :
    Types29.Few X := by
  rcases small with a|a
  · exact .inl (show rowCount (gram X) ≤ 5 from
      Nat.le_of_lt_succ (lt_of_le_of_ne a (no_six s n high)))
  have b := no_six (trans_sign s) (trans_normal n) (by rw [det_transpose];exact high)
  exact .inr (show rowCount (gram Xᵀ) ≤ 5 from Nat.le_of_lt_succ (lt_of_le_of_ne a b))

theorem bound (s : Signs X) (n : Normal X) (small : Few X) :
    X.det.natAbs ≤ 1188957517256767569920 := by
  by_contra! gt
  exact gt.not_ge (Types29.bound s n (reduce s n gt.le small))

theorem precise (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Few X ↔ X.det.natAbs = 1188957517256767569920 ∧
      rowCount (gram X) = 5 ∧ rowCount (gram Xᵀ) = 5 ∧
      ∃ f g : I → Types29.J, Types29.SolomonFrame X f g := by
  refine ⟨fun a => (Types29.precise s n high).mp (reduce s n high a),?_⟩
  rintro ⟨_,b,_⟩
  exact .inl (by omega)

theorem sharp :
    (∀ X : Sq 29, Signs X → Normal X → Few X → X.det.natAbs ≤ 1188957517256767569920) ∧
    (∃ X : Sq 29, Signs X ∧ Normal X ∧ rowCount (gram X) = 5 ∧
      rowCount (gram Xᵀ) = 5 ∧ X.det.natAbs = 1188957517256767569920) :=
  ⟨fun _ => bound, Types29.sharp.2⟩

theorem beyond (s : Signs X) (n : Normal X) (gt : 1188957517256767569920 < X.det.natAbs) :
    7 ≤ rowCount (gram X) ∧ 7 ≤ rowCount (gram Xᵀ) :=
  ⟨Nat.lt_of_not_ge (fun q => gt.not_ge (bound s n (.inl q))),
   Nat.lt_of_not_ge (fun q => gt.not_ge (bound s n (.inr q)))⟩

#check no_six
#check precise
#check sharp
#print axioms no_six
#print axioms precise
#print axioms sharp
#print axioms beyond
end Six29
