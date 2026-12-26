import Six29.Panels
import Six29.Fields

/-!
# Six distinct rows survive label compression
-/
namespace Six29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 6}
variable (t : Frame X f C)
include t

theorem distinct (h : 6 ≤ rowCount (gram X)) : Function.Injective C := by
  let U := (Finset.univ : SetN 6).image C
  let expand (r : J → ℤ) : I → ℤ := fun j => r (f j)
  have sub : Finset.univ.image (fun i => shifted (gram X) i) ⊆ U.image expand := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_image.mpr
      ⟨C (f i),Finset.mem_image.mpr ⟨f i,Finset.mem_univ _,rfl⟩,?_⟩
    funext j
    rw [shifted,t.gram_eq,add_sub_cancel_left,entry]
  have eq : U.card = (Finset.univ : SetN 6).card := by
    apply le_antisymm Finset.card_image_le
    rw [Finset.card_univ,Fintype.card_fin]
    exact (h.trans (Finset.card_le_card sub)).trans Finset.card_image_le
  exact fun a b k => Finset.card_image_iff.mp eq (Finset.mem_univ a) (Finset.mem_univ b) k

set_option maxHeartbeats 4000000 in
theorem unique (h : 6 ≤ rowCount (gram X)) :
    duplicates (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) (C 0 5) (C 1 5) (C 2 5) (C 3 5) (C 4 5) = false := by
  rw [duplicates,decide_eq_false_iff_not]
  rintro (⟨u,e2,e3,e4,e5⟩ |
    ⟨u,e1,e3,e4,e5⟩ |
    ⟨u,e0,e3,e4,e5⟩ |
    ⟨u,e1,e2,e4,e5⟩ |
    ⟨u,e0,e2,e4,e5⟩ |
    ⟨u,e0,e1,e4,e5⟩ |
    ⟨u,e1,e2,e3,e5⟩ |
    ⟨u,e0,e2,e3,e5⟩ |
    ⟨u,e0,e1,e3,e5⟩ |
    ⟨u,e0,e1,e2,e5⟩ |
    ⟨u,e1,e2,e3,e4⟩ |
    ⟨u,e0,e2,e3,e4⟩ |
    ⟨u,e0,e1,e3,e4⟩ |
    ⟨u,e0,e1,e2,e4⟩ |
    ⟨u,e0,e1,e2,e3⟩)
  · apply (show (0:J) ≠ 1 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.self 0).trans (u.symm.trans (t.reversed 0 1).symm)
    · exact u.trans (t.self 1).symm
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  · apply (show (0:J) ≠ 2 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.self 0).trans (u.symm.trans (t.reversed 0 2).symm)
    · exact e1.trans (t.reversed 1 2).symm
    · exact u.trans (t.self 2).symm
    · exact e3
    · exact e4
    · exact e5
  · apply (show (1:J) ≠ 2 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 1).trans (e0.trans (t.reversed 0 2).symm)
    · exact (t.self 1).trans (u.symm.trans (t.reversed 1 2).symm)
    · exact u.trans (t.self 2).symm
    · exact e3
    · exact e4
    · exact e5
  · apply (show (0:J) ≠ 3 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.self 0).trans (u.symm.trans (t.reversed 0 3).symm)
    · exact e1.trans (t.reversed 1 3).symm
    · exact e2.trans (t.reversed 2 3).symm
    · exact u.trans (t.self 3).symm
    · exact e4
    · exact e5
  · apply (show (1:J) ≠ 3 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 1).trans (e0.trans (t.reversed 0 3).symm)
    · exact (t.self 1).trans (u.symm.trans (t.reversed 1 3).symm)
    · exact e2.trans (t.reversed 2 3).symm
    · exact u.trans (t.self 3).symm
    · exact e4
    · exact e5
  · apply (show (2:J) ≠ 3 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 2).trans (e0.trans (t.reversed 0 3).symm)
    · exact (t.reversed 1 2).trans (e1.trans (t.reversed 1 3).symm)
    · exact (t.self 2).trans (u.symm.trans (t.reversed 2 3).symm)
    · exact u.trans (t.self 3).symm
    · exact e4
    · exact e5
  · apply (show (0:J) ≠ 4 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.self 0).trans (u.symm.trans (t.reversed 0 4).symm)
    · exact e1.trans (t.reversed 1 4).symm
    · exact e2.trans (t.reversed 2 4).symm
    · exact e3.trans (t.reversed 3 4).symm
    · exact u.trans (t.self 4).symm
    · exact e5
  · apply (show (1:J) ≠ 4 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 1).trans (e0.trans (t.reversed 0 4).symm)
    · exact (t.self 1).trans (u.symm.trans (t.reversed 1 4).symm)
    · exact e2.trans (t.reversed 2 4).symm
    · exact e3.trans (t.reversed 3 4).symm
    · exact u.trans (t.self 4).symm
    · exact e5
  · apply (show (2:J) ≠ 4 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 2).trans (e0.trans (t.reversed 0 4).symm)
    · exact (t.reversed 1 2).trans (e1.trans (t.reversed 1 4).symm)
    · exact (t.self 2).trans (u.symm.trans (t.reversed 2 4).symm)
    · exact e3.trans (t.reversed 3 4).symm
    · exact u.trans (t.self 4).symm
    · exact e5
  · apply (show (3:J) ≠ 4 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 3).trans (e0.trans (t.reversed 0 4).symm)
    · exact (t.reversed 1 3).trans (e1.trans (t.reversed 1 4).symm)
    · exact (t.reversed 2 3).trans (e2.trans (t.reversed 2 4).symm)
    · exact (t.self 3).trans (u.symm.trans (t.reversed 3 4).symm)
    · exact u.trans (t.self 4).symm
    · exact e5
  · apply (show (0:J) ≠ 5 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.self 0).trans (u.symm.trans (t.reversed 0 5).symm)
    · exact e1.trans (t.reversed 1 5).symm
    · exact e2.trans (t.reversed 2 5).symm
    · exact e3.trans (t.reversed 3 5).symm
    · exact e4.trans (t.reversed 4 5).symm
    · exact u.trans (t.self 5).symm
  · apply (show (1:J) ≠ 5 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 1).trans (e0.trans (t.reversed 0 5).symm)
    · exact (t.self 1).trans (u.symm.trans (t.reversed 1 5).symm)
    · exact e2.trans (t.reversed 2 5).symm
    · exact e3.trans (t.reversed 3 5).symm
    · exact e4.trans (t.reversed 4 5).symm
    · exact u.trans (t.self 5).symm
  · apply (show (2:J) ≠ 5 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 2).trans (e0.trans (t.reversed 0 5).symm)
    · exact (t.reversed 1 2).trans (e1.trans (t.reversed 1 5).symm)
    · exact (t.self 2).trans (u.symm.trans (t.reversed 2 5).symm)
    · exact e3.trans (t.reversed 3 5).symm
    · exact e4.trans (t.reversed 4 5).symm
    · exact u.trans (t.self 5).symm
  · apply (show (3:J) ≠ 5 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 3).trans (e0.trans (t.reversed 0 5).symm)
    · exact (t.reversed 1 3).trans (e1.trans (t.reversed 1 5).symm)
    · exact (t.reversed 2 3).trans (e2.trans (t.reversed 2 5).symm)
    · exact (t.self 3).trans (u.symm.trans (t.reversed 3 5).symm)
    · exact e4.trans (t.reversed 4 5).symm
    · exact u.trans (t.self 5).symm
  · apply (show (4:J) ≠ 5 by decide)
    apply t.distinct h
    funext k
    fin_cases k
    · exact (t.reversed 0 4).trans (e0.trans (t.reversed 0 5).symm)
    · exact (t.reversed 1 4).trans (e1.trans (t.reversed 1 5).symm)
    · exact (t.reversed 2 4).trans (e2.trans (t.reversed 2 5).symm)
    · exact (t.reversed 3 4).trans (e3.trans (t.reversed 3 5).symm)
    · exact (t.self 4).trans (u.symm.trans (t.reversed 4 5).symm)
    · exact u.trans (t.self 5).symm

end Six29.Frame
