import Panel25.Inequalities
import Panel25.Tests

/-!
# Proof of coverage of the scalar endpoint tests
-/

namespace Panel25.Box

variable {m a b c : ℤ} {x y z w : V}

private theorem complete : axis.all test = true := by
  simp only [axis,List.all_cons,List.all_nil,Bool.and_true,
    block0,block1,block2,block3,block4,block5,block6,
    block7,block8,block9,block10,block11,block12,block13,
    block14,block15,block16,block17,block18,block19,block20,
    block21,block22,block23,block24,block25,block26]

private theorem inside (h : a.natAbs < 14) : a ∈ axis := by
  simp only [axis,List.mem_cons,List.not_mem_nil]
  omega

theorem checked (h : allowed a b c = true) (s : small a b c = true) :
    basic a b c = true ∧ ∀ m ∈ modes, stage2 m (corner m a b c) = true ∧
      stage3 m (corner m a b c) = true ∧ stage4 m (corner m a b c) = true := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true s
  have k := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp complete _ (inside ha)) _ (inside hb)) _ (inside hc)
  simpa only [cell,h,s,Bool.and_self,↓reduceIte,Bool.and_eq_true,
    List.all_eq_true,and_assoc] using k

def Corner (m : ℤ) (w : V) : Prop :=
  ∃ a b c, allowed a b c = true ∧ small a b c = true ∧ w = corner m a b c

theorem allowed_swap (h : allowed a b c = true) : allowed a c b = true := by
  simp only [allowed, decide_eq_true_eq] at h ⊢
  rw [show energy a c b = energy a b c by unfold energy; ring]
  omega

theorem small_swap (h : small a b c = true) : small a c b = true := by
  simp only [small, decide_eq_true_eq] at h ⊢
  omega

theorem Corner.swap (h : Corner m w) : Corner m w.swap := by
  obtain ⟨a,b,c,h,s,rfl⟩ := h
  refine ⟨a,c,b,allowed_swap h,small_swap s,?_⟩
  simp only [corner,V.swap,cap,show energy a c b = energy a b c by unfold energy; ring,
    show a+c+b = a+b+c by ring]

theorem Corner.next (h : Corner m w) (hm : m ∈ modes)
    (k : 26*1484*(X m).N < area (X m) w) : w = Y m ∨ w = Z m := by
  obtain ⟨a,b,c,h,s,rfl⟩ := h
  exact (of_decide_eq_true (((checked h s).2 m hm).1)).resolve_left k.not_ge

theorem Corner.third (h : Corner m w) (hm : m ∈ modes)
    (k : target * area (X m) (Y m) ≤ mass (X m) (Y m) w ^ 2) :
    w = Z m ∨ (m = 1 ∧ (w = E ∨ w = F)) := by
  obtain ⟨a,b,c,h,s,rfl⟩ := h
  exact (of_decide_eq_true (((checked h s).2 m hm).2.1)).resolve_left k.not_gt

theorem Corner.last (h : Corner m w) (hm : m ∈ modes)
    (hz : z = Z m ∨ (m = 1 ∧ (z = E ∨ z = F))) : ¬ High (X m) (Y m) z w := by
  obtain ⟨a,b,c,h,s,rfl⟩ := h
  have last := of_decide_eq_true (((checked h s).2 m hm).2.2)
  unfold High
  rw [← Int.natCast_natAbs]
  rcases hz with rfl | ⟨rfl,rfl|rfl⟩
  · have l := last.1
    omega
  · have l := (last.2.resolve_left (not_not.mpr rfl)).1
    omega
  · have l := (last.2.resolve_left (not_not.mpr rfl)).2
    omega

theorem first_bound (hm : m ∈ modes) : (26*1484)^3 * (X m).N < target := by
  simp [modes] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide

end Panel25.Box
