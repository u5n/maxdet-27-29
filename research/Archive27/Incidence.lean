import Archive27.Corner

/-!
# Corner incidences

Orient the first 21 entries positively and the final six negatively.
For two distinct trailing columns the common positive entries in this
orientation account for exactly three minus the sum of the two degrees.
This forces at most one degree greater than one on either side. A vertex
of degree three accounts for every edge. A vertex of degree two has
only degree-one neighbours. These conditions hold on both sides.
-/

namespace Archive27.Contrast

open Finset Matrix
open Exact (Sq Signs)

def weight (i : Fin 27) := 1 - 2 * small i

def overlap (Y : Sq 27) (i j : Fin 27) : ℕ :=
  ∑ k, if Y k i = weight k ∧ Y k j = weight k then 1 else 0

variable {Y : Sq 27} {o : Bool}

theorem Model.weighted (m : Model Y o) (j : Fin 27) (hj : 21 ≤ j.val) :
    ∑ k, weight k * Y k j = -9 - 4 * (colDefects Y j : ℤ) := by
  have w : ∀ k, weight k = F 0 k + F 1 k + F 2 k + 2 * small k :=
    by decide +kernel
  have z : slot j = 3 := by rw [Fin.ext_iff,slot];change j.val / 7 = 3;omega
  have basic : ∀ b : Bool, ∀ i : Fin 3, recipe b 3 i = -7 := by decide +kernel
  have e (i : Fin 3) : ∑ k, F i k * Y k j = -7 := by
    rw [← Matrix.mul_apply,m.quotient,T_frame,z,basic]
  have h := col_count m.signs j
  rw [small,ite_eq_left hj,mul_one,mul_one] at h
  have q : ∑ k, small k * Y k j = colSum Y j := by
    rw [colSum,Matrix.mul_apply];rfl
  simp only [w,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,e,q]
  omega

theorem Model.intersections (m : Model Y o) (i j : Fin 27)
    (hi : 21 ≤ i.val) (hj : 21 ≤ j.val) (h : i ≠ j) :
    colDefects Y i + colDefects Y j + overlap Y i j = 3 := by
  have c : ∑ k, Y k i * Y k j = 3 := by
    have e := congrArg (fun A : Sq 27 => A i j) m.cols
    have l : i.val / 7 = j.val / 7 := by omega
    simpa only [Exact.gram_entry,Matrix.transpose_apply,winner,Matrix.of_apply,
      ite_eq_right h,ite_eq_left l] using e
  have count : 4 * (overlap Y i j : ℤ) =
      ∑ k, (1 + weight k * Y k i + weight k * Y k j + Y k i * Y k j) := by
    rw [overlap,Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases m.signs k i with a|a <;> rcases m.signs k j with b|b <;>
      by_cases p : 21 ≤ k.val <;> norm_num [weight,small,p,a,b]
  simp only [Finset.sum_add_distrib,m.weighted i hi,m.weighted j hj,c,
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at count
  omega

theorem Model.degrees (m : Model Y o) (i j : Fin 27)
    (hi : 21 ≤ i.val) (hj : 21 ≤ j.val) (h : i ≠ j) :
    colDefects Y i + colDefects Y j ≤ 3 := by
  have e := m.intersections i j hi hj h
  omega

theorem Model.shared_negative (m : Model Y o) (i j k : Fin 27)
    (hi : 21 ≤ i.val) (hj : 21 ≤ j.val) (hk : 21 ≤ k.val) (h : i ≠ j)
    (a : Y k i = -1) (b : Y k j = -1) :
    colDefects Y i = 1 ∧ colDefects Y j = 1 := by
  have lb {f : Fin 27 → ℕ} (p : f k = 1) : 1 ≤ ∑ u, f u := by
    rw [← p]
    exact Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have n : 1 ≤ overlap Y i j := by
    apply lb
    norm_num [a,b,weight,small,hk]
  have u : 1 ≤ colDefects Y i := by apply lb;simp [a,hk,hi]
  have v : 1 ≤ colDefects Y j := by apply lb;simp [b,hk,hj]
  have e := m.intersections i j hi hj h
  omega

theorem Model.degree (m : Model Y o) (i : Fin 27) : colDefects Y i ≤ 3 := by
  by_cases hi : 21 ≤ i.val
  · by_cases h : i = 21
    · have e := m.degrees i 22 hi (by decide) (by rw [h];decide)
      omega
    · have e := m.degrees i 21 hi (by decide) h
      omega
  · simp [colDefects,hi]

theorem Model.three_star (m : Model Y o) (i : Fin 27) (h : colDefects Y i = 3) :
    defects Y = 3 := by
  have hi : 21 ≤ i.val := by
    by_contra l
    simp [colDefects,l] at h
  rw [defects,Finset.sum_eq_single i, h]
  · intro j _ hj
    by_cases g : 21 ≤ j.val
    · have e := m.degrees j i g hi hj
      omega
    · simp [colDefects,g]
  · simp

#print axioms Model.intersections
#print axioms Model.shared_negative
#print axioms Model.three_star

end Archive27.Contrast
