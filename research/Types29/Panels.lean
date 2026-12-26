import Types29.Represent
import Panel26.Result

/-!
# Independent sets in the weighted class graph
-/
namespace Types29
open Exact Matrix
variable {X : Sq 29} {f : I → J} {C : Sq 5}

def Narrow (s : J → ℤ) (C : Sq 5) : Prop :=
  ∀ U : SetN 5, (∀ a ∈ U, ∀ b ∈ U, C a b = 1) → ∑ a ∈ U, s a ≤ 25

theorem Frame.narrow (t : Frame X f C) (high : 1188957517256767569920 ≤ X.det.natAbs) :
    Narrow (sizes f) C := by
  intro U hU
  let P := U.biUnion (members f)
  have mem (i) : i ∈ P ↔ f i ∈ U := by
    simp [P,members]
  have panel : DoublePanel.Panel X P := by
    intro i hi j hj ne
    rw [t.gram_eq,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne ne,
      smul_eq_mul,mul_zero,zero_add,entry,hU _ ((mem i).mp hi) _ ((mem j).mp hj),abs_one]
  have e : P.card = ∑ a ∈ U, (members f a).card := by
    apply Finset.card_biUnion
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have bound := Panel26.at_most t.signs high (Or.inl panel)
  rw [e] at bound
  unfold sizes
  exact_mod_cast bound

theorem Frame.reversed (t : Frame X f C) (i j : J) : C j i = C i j :=
  congrArg (fun A : Sq 5 => A i j) t.symm

end Types29
