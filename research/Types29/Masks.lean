import Types29.Fields
import Types29.Panels

/-!
# Testing the weights of independent subsets

The five tests group subsets by their largest element. Only the
upper triangle of the class matrix is used in the scalar tests.
-/
namespace Types29.Frame
open Exact Matrix Scalar
variable {X : Sq 29} {f : I → J} {C : Sq 5}
variable (t : Frame X f C)
include t

private theorem permitted (n : Narrow (sizes f) C) (U : SetN 5)
    (h : ∀ i ∈ U, ∀ j ∈ U, i < j → C i j = 1) : ∑ i ∈ U, sizes f i ≤ 25 := by
  apply n
  intro i hi j hj
  rcases lt_trichotomy i j with a|a|a
  · exact h i hi j hj a
  · subst i
    exact t.self _
  · rw [t.reversed j i]
    exact h j hj i hi a

theorem clean1 (n : Narrow (sizes f) C) : ¬ 25 < (shape (sizes f)).a := by
  have k := t.permitted n {0} (by simp)
  simpa [shape] using k

set_option maxHeartbeats 3000000

theorem clean2 (n : Narrow (sizes f) C) :
    panel2 (shape (sizes f)) (C 0 1) = false := by
  rw [panel2,decide_eq_false_iff_not]
  simp only [shape]
  rintro (e |
    ⟨e,h01⟩)
  · apply e.not_ge
    have k := t.permitted n {1} (by
      simp only [Finset.mem_singleton,forall_eq]
      norm_num)
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,1} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h01])
    simpa [Finset.sum_insert,add_assoc] using k

theorem clean3 (n : Narrow (sizes f) C) :
    panel3 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) = false := by
  rw [panel3,decide_eq_false_iff_not]
  simp only [shape]
  rintro (e |
    ⟨e,h02⟩ |
    ⟨e,h12⟩ |
    ⟨e,h01,h02,h12⟩)
  · apply e.not_ge
    have k := t.permitted n {2} (by
      simp only [Finset.mem_singleton,forall_eq]
      norm_num)
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,2} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h02])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {1,2} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h12])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,1,2} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h01,h02,h12])
    simpa [Finset.sum_insert,add_assoc] using k

theorem clean4 (n : Narrow (sizes f) C) :
    panel4 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) = false := by
  rw [panel4,decide_eq_false_iff_not]
  simp only [shape]
  rintro (e |
    ⟨e,h03⟩ |
    ⟨e,h13⟩ |
    ⟨e,h23⟩ |
    ⟨e,h01,h03,h13⟩ |
    ⟨e,h02,h03,h23⟩ |
    ⟨e,h12,h13,h23⟩ |
    ⟨e,h01,h02,h03,h12,h13,h23⟩)
  · apply e.not_ge
    have k := t.permitted n {3} (by
      simp only [Finset.mem_singleton,forall_eq]
      norm_num)
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,3} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h03])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {1,3} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h13])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {2,3} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h23])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,1,3} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h01,h03,h13])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,2,3} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h02,h03,h23])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {1,2,3} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h12,h13,h23])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,1,2,3} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h01,h02,h03,h12,h13,h23])
    simpa [Finset.sum_insert,add_assoc] using k

theorem clean5 (n : Narrow (sizes f) C) :
    panel5 (shape (sizes f)) (C 0 1) (C 0 2) (C 1 2) (C 0 3) (C 1 3) (C 2 3) (C 0 4) (C 1 4) (C 2 4) (C 3 4) = false := by
  rw [panel5,decide_eq_false_iff_not]
  simp only [shape]
  rintro (e |
    ⟨e,h04⟩ |
    ⟨e,h14⟩ |
    ⟨e,h24⟩ |
    ⟨e,h34⟩ |
    ⟨e,h01,h04,h14⟩ |
    ⟨e,h02,h04,h24⟩ |
    ⟨e,h03,h04,h34⟩ |
    ⟨e,h12,h14,h24⟩ |
    ⟨e,h13,h14,h34⟩ |
    ⟨e,h23,h24,h34⟩ |
    ⟨e,h01,h02,h04,h12,h14,h24⟩ |
    ⟨e,h01,h03,h04,h13,h14,h34⟩ |
    ⟨e,h02,h03,h04,h23,h24,h34⟩ |
    ⟨e,h12,h13,h14,h23,h24,h34⟩ |
    ⟨e,h01,h02,h03,h04,h12,h13,h14,h23,h24,h34⟩)
  · apply e.not_ge
    have k := t.permitted n {4} (by
      simp only [Finset.mem_singleton,forall_eq]
      norm_num)
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h04])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {1,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h14])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {2,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h24])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {3,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h34])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,1,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h01,h04,h14])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,2,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h02,h04,h24])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,3,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h03,h04,h34])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {1,2,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h12,h14,h24])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {1,3,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h13,h14,h34])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {2,3,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h23,h24,h34])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,1,2,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h01,h02,h04,h12,h14,h24])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,1,3,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h01,h03,h04,h13,h14,h34])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,2,3,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h02,h03,h04,h23,h24,h34])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {1,2,3,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h12,h13,h14,h23,h24,h34])
    simpa [Finset.sum_insert,add_assoc] using k
  · apply e.not_ge
    have k := t.permitted n {0,1,2,3,4} (by
      simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
      norm_num [h01,h02,h03,h04,h12,h13,h14,h23,h24,h34])
    simpa [Finset.sum_insert,add_assoc] using k

end Types29.Frame
