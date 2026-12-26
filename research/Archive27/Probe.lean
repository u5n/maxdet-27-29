import Archive27.Leaders

/-!
# The 507 and 21 identities

For the signed test vector w on the 21 ordinary coordinates the scores
s = Y w have sum of squares 507. The sum of the three contrasts is 21.
-/

namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq gram)

variable {Y : Sq 27} {o : Bool} {a : J → I}

def scores (Y : Sq 27) (w : V) : V := fun i => dot (Y i) w

private theorem exchange (Y : Sq 27) (v : V) :
    ∑ i, scores Y v i * scores Y v i =
    ∑ j, v j * (∑ k, gram Yᵀ j k * v k) := by
  simp only [scores,dot,Exact.gram_entry,Matrix.transpose_apply,Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem winner_entry : ∀ i j : I, winner i j =
    (if j=i then 24 else 0) + 4 * B 0 i * B 0 j + 4 * B 1 i * B 1 j +
      4 * B 2 i * B 2 j + 4 * small i * small j - 1 := by
  have e : ∀ p : I × I, winner p.1 p.2 =
      (if p.2=p.1 then 24 else 0) + 4 * B 0 p.1 * B 0 p.2 +
        4 * B 1 p.1 * B 1 p.2 + 4 * B 2 p.1 * B 2 p.2 +
        4 * small p.1 * small p.2 - 1 := by decide +kernel
  exact fun i j => e (i,j)

private theorem action (v : V) (j : I) : ∑ k, winner j k * v k =
    24 * v j + 4 * B 0 j * part v 0 + 4 * B 1 j * part v 1 +
      4 * B 2 j * part v 2 + 4 * small j * tailSum v - ∑ k, v k := by
  simp only [winner_entry,sub_mul,add_mul,ite_mul,zero_mul,one_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte,mul_assoc,part,tailSum,Finset.mul_sum]

theorem probe_value (m : Model Y o) (h : Leaders Y a) (j : I) :
    ∑ k, winner j k * probe Y o a k = 24 * probe Y o a j + 4 * big j - 3 := by
  have r : ∑ k, probe Y o a k = 3 := by
    rw [all,combined,probe_part m h,probe_part m h,probe_part m h,probe_tail]
    decide
  rw [action,r,probe_part m h,probe_part m h,probe_part m h,probe_tail,← B_combine]
  ring

theorem square_sum (m : Model Y o) (h : Leaders Y a) :
    let s := scores Y (probe Y o a)
    ∑ i, s i * s i = 507 := by
  let w := probe Y o a
  have point (i : I) : w i * (24 * w i + 4 * big i - 3) = 24 * big i + w i := by
    have z : big i * w i = w i := by
      by_cases e : 21 ≤ i.val
      · rw [show w i = 0 from probe_off _ _ _ _ e,mul_zero]
      · simp [big,small,e]
    have sq : w i * w i = big i := probe_sq m a i
    linarith only [sq,z]
  have r : ∑ k, w k = 3 := by
    change ∑ k, probe Y o a k = 3
    rw [all,combined,probe_part m h,probe_part m h,probe_part m h,probe_tail]
    decide
  dsimp only
  rw [exchange,m.cols]
  simp only [probe_value m h]
  change ∑ i, w i * (24 * w i + 4 * big i - 3) = 507
  simp only [point,Finset.sum_add_distrib,← Finset.mul_sum,big_sum,r]
  decide

theorem probe_axis (m : Model Y o) (h : Leaders Y a) (g : J) :
    ∑ i, F g i * scores Y (probe Y o a) i = 7 := by
  let w := probe Y o a
  have f (b : J) : ∑ k, F b k * w k = 1 := by
    have e := probe_part m h b
    simp only [part,B_F,add_mul,Finset.sum_add_distrib] at e
    change (∑ k, F b k * w k) + tailSum (probe Y o a) = 1 at e
    rwa [probe_tail,add_zero] at e
  calc
    _ = ∑ j, (F * Y) g j * w j := by
      simp only [scores,dot,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    _ = ∑ b, T o g b * (∑ k, F b k * w k) := by
      rw [m.quotient]
      simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    _ = 7 := by
      simp only [f,mul_one]
      exact (show ∀ b : Bool, ∀ i : J, ∑ k, T b i k = 7 by decide +kernel) o g

def coeff (i : I) := 1 - 4 * small i

theorem weighted_sum (m : Model Y o) (h : Leaders Y a) :
    ∑ i, coeff i * scores Y (probe Y o a) i = 21 := by
  have q : ∀ i, coeff i = F 0 i + F 1 i + F 2 i := by decide +kernel
  simp only [q,add_mul,Finset.sum_add_distrib,probe_axis m h]
  decide

end Archive27.Contrast.Blocks
