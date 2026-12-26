import Global27.Pinned

/-! # Removal of exceptional pairs while keeping a fixed −1 minor -/
namespace Global27.Width
open Order27 Order27.Extensions
variable {α : Type} [Fintype α] [DecidableEq α] {G : Mat α} {S : Finset α}

def Calm (G : Mat α) (S : Finset α) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G i j = -1

theorem patch (p : High G) (a : Calm G S) (bad : ¬OrdinaryMatrix G) :
    ∃ H, High H ∧ Calm H S ∧ step5 (level G) ≤ level H := by
  unfold OrdinaryMatrix at bad
  push Not at bad
  obtain ⟨i,j,ne,l,r⟩ := bad
  have keep (w) : Calm (edit G i j w) S := by
    intro k hk m hm diff
    have g : ¬ (k=i ∧ m=j) := fun e => l (a _ (e.1 ▸ hk) _ (e.2 ▸ hm) ne)
    have h : ¬ (k=j ∧ m=i) := fun e => l (a _ (e.2 ▸ hm) _ (e.1 ▸ hk) ne)
    rw [edit_other G w g h]
    exact a _ hk _ hm diff
  rcases p.entries ne with e|e|e|e
  · obtain ⟨h,v⟩ := p.fix5 ne e
    exact ⟨_,h,keep _,v⟩
  · contradiction
  · contradiction
  obtain ⟨h,v⟩ := p.fix7 ne e
  exact ⟨_,h,keep _,(step5_le_step7 p.large).trans v⟩

theorem heal (p : High G) (a : Calm G S) :
    ∃ H, High H ∧ Calm H S ∧ OrdinaryMatrix H := by
  by_cases done : OrdinaryMatrix G
  · exact ⟨G,p,a,done⟩
  obtain ⟨H,q,b,v⟩ := patch p a done
  by_cases yes : OrdinaryMatrix H
  · exact ⟨H,q,b,yes⟩
  obtain ⟨K,r,c,w⟩ := patch q b yes
  have lower := (step5_mono p.large).trans v
  have reach := (step5_mono lower).trans w
  exact ⟨K,r,c,ordinary_of_level r (triple_excess.trans_le (step5_mono reach))⟩

end Global27.Width
