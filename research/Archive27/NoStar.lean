import Archive27.Residue
import Archive27.Shapes

/-!
# At most seventeen trailing corners

A degree-three vertex would force the ordinary scores into residue
classes with too great a total quadratic cost. This removes both
orientations of the three-edge star from the nineteen provisional codes.
-/

namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq)

variable {Y : Sq 27} {o : Bool} {a : J → I} {r : I}

private theorem integer_gap (v : ℤ) : 0 ≤ v*v-v := by
  rcases show v ≤ 0 ∨ 1 ≤ v by omega with h|h
  · nlinarith
  nlinarith

private theorem residue_gap (v : ℤ) (h : 12 ∣ v+5) : 30 ≤ v*v-v := by
  rcases show v ≤ -5 ∨ 7 ≤ v by omega with lo|hi
  · nlinarith [mul_nonneg (show 0 ≤ -v-5 by omega) (show 0 ≤ 6-v by omega)]
  nlinarith [mul_nonneg (show 0 ≤ v+5 by omega) (show 0 ≤ v-6 by omega)]

private theorem per_row (s : Star Y o r) (h : Leaders Y a) (i : I) :
    let y := scores Y (probe Y o a) i
    (-15) * (big i * x Y i) - 2 * small i ≤ y * y - coeff i * y := by
  dsimp only
  by_cases hi : i.val < 21
  · have off : small i = 0 := ite_eq_right (not_le.mpr hi)
    rw [big,coeff,off]
    rcases s.range i hi with z|z
    · rw [z]
      simpa using integer_gap (scores Y (probe Y o a) i)
    rw [z]
    linarith only [residue_gap _ (residue s h i hi z)]
  have on : small i = 1 := ite_eq_left (not_lt.mp hi)
  rw [big,coeff,on]
  linarith only [integer_gap (scores Y (probe Y o a) i + 2)]

theorem Star.impossible (s : Star Y o r) : False := by
  obtain ⟨a,h⟩ := s.leaders
  have q := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per_row s h i)
  have m := square_sum s.model h
  dsimp only at m
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,small_sum,m,weighted_sum s.model h] at q
  change -15 * total (x Y) - 2 * 6 ≤ 507 - 21 at q
  rw [total_x s.model,s.corner] at q
  omega

theorem no_three (m : Model Y o) (j : I) : colDefects Y j ≤ 2 := by
  by_cases hj : 21 ≤ j.val
  · by_contra! h
    have v := m.degree j
    have s : Star Yᵀ (!o) j := ⟨m.transpose,hj,by rw [Matrix.transpose_transpose]; omega⟩
    exact s.impossible
  simp [colDefects,hj]

#print axioms Star.impossible
#print axioms no_three

end Archive27.Contrast.Blocks

namespace Archive27.Contrast.Corner
open Matrix
open Exact (Sq Signs gram)

variable {Y : Sq 27} {o : Bool}

def types : List (ℕ × ℕ × ℕ) :=
  menu.filter (fun t => decide (t.1 ≤ 2 ∧ t.2.1 ≤ 2))

theorem seventeen : types.length = 17 ∧ types.Nodup := by decide +kernel

theorem centre_size (m : Model Y o) (b : Bool) : amount Y (tag b) ≤ 2 := by
  by_cases h : amount Y (tag b) = 0
  · omega
  have pos : 0 < Fintype.card {e : Edge Y // color e = tag b} := Nat.pos_of_ne_zero h
  obtain ⟨⟨e,he⟩⟩ := Fintype.card_pos_iff.mp pos
  have rel (f : Edge Y) : color f = tag b ↔ project b f = project b e := by
    rw [same_endpoint m,he]
    constructor
    · exact fun u => .inr ⟨u,rfl⟩
    · rintro (rfl | ⟨u,_⟩)
      · exact he
      · exact u
  have d : amount Y (tag b) = degree Y b (project b e) := by
    rw [← fibre_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight rel)
  rw [d]
  exact Blocks.no_three (model m b) _

theorem classified (m : Model Y o) : code Y ∈ types := by
  rw [types,List.mem_filter,decide_eq_true_eq]
  exact ⟨code_mem m,centre_size m false,centre_size m true⟩

theorem normal {X : Sq 27} (s : Signs X) (h : ∀ j, ∏ i, X i j = 1)
    (left : Standard (gram X)) :
    ∃ (u v : Equiv.Perm (Fin 27)) (o : Bool),
      Model (X.submatrix u v) o ∧ code (X.submatrix u v) ∈ types := by
  obtain ⟨u,v,b,m⟩ := normal_form s h left
  exact ⟨u,v,b,m,classified m⟩

#print axioms seventeen
#print axioms classified
#print axioms normal

end Archive27.Contrast.Corner
