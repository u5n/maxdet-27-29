import Archive27.Deviation

/-!
# The case of five negative entries in the corner

The deviation vector has one positive ordinary coordinate in the heavy
row's own block. Removing these two coordinates leaves a vector of mass
-4 on the ordinary rows and +2 on the trailing rows. Its negative
ordinary coordinates lie outside the heavy block.
-/
namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq)
variable {Y : Sq 27} {o : Bool} {r q : I}

structure Five (Y : Sq 27) (o : Bool) (r q : I) : Prop where
  heavy : Heavy Y o r
  count : defects Y = 5
  same : q.val/7 = r.val/7
  zero : x Y q = 0

def singleAt (k : I) (i : I) : ℤ := if i=k then 1 else 0

def residual (Y : Sq 27) (r q : I) (i : I) :=
  c Y i + 4*singleAt r i - 2*singleAt q i

theorem Heavy.five (h : Heavy Y o r) (d : defects Y = 5) : ∃ q, Five Y o r q := by
  obtain ⟨g,hg⟩ := exists_B h.main
  by_contra bad
  have step (i : I) : B g i * c Y i ≤ -4 * singleAt r i := by
    by_cases e : i=r
    · subst i
      simp [singleAt,B,hg,heavy_c h]
    rw [singleAt,ite_eq_right e,mul_zero]
    by_cases z : i.val/7 = g.val
    · have hi := B_lt z
      have l := c_upper h.model i hi
      have a := c_even h.model i
      have b : c Y i ≠ 2 := by
        intro x
        rw [c_big _ _ hi] at x
        exact bad ⟨i,h,d,z.trans hg.symm,by omega⟩
      rw [B,ite_eq_left z,one_mul]
      omega
    rw [B,ite_eq_right z,zero_mul]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
  rw [← part,c_part h.model,← Finset.mul_sum,show ∑ i, singleAt r i = 1 by simp [singleAt]] at sum
  have e := corner_count h.model.signs
  omega

namespace Five

theorem main (s : Five Y o r q) : q.val < 21 := by
  have a := s.heavy.main
  have b := s.same
  omega

theorem ne (s : Five Y o r q) : q ≠ r := by
  intro e
  have h := s.zero
  rw [e,s.heavy.low] at h
  omega

theorem corner (s : Five Y o r q) : cornerSum Y = 26 := by
  have t := corner_count s.heavy.model.signs
  have d := s.count
  omega

theorem c_q (s : Five Y o r q) : c Y q = 2 := by
  rw [c_big _ _ s.main,s.zero,zero_add]

theorem res_r (s : Five Y o r q) : residual Y r q r = 0 := by
  simp [residual,singleAt,s.ne.symm,heavy_c s.heavy]

theorem res_q (s : Five Y o r q) : residual Y r q q = 0 := by
  simp [residual,singleAt,s.ne,s.c_q]

theorem res_small (s : Five Y o r q) (i : I) (hi : 21 ≤ i.val) :
    residual Y r q i = c Y i := by
  have hr := s.heavy.main
  have hq := s.main
  have nr : i ≠ r := fun e => by rw [e] at hi;omega
  have nq : i ≠ q := fun e => by rw [e] at hi;omega
  simp [residual,singleAt,nr,nq]

private def cost (Y : Sq 27) (r q : I) (i : I) :=
  (c Y i * c Y i + 2*c Y i) - 8*singleAt r i - 8*singleAt q i - 4*(small i * c Y i)

private theorem cost_total (s : Five Y o r q) : ∑ i, cost Y r q i = 0 := by
  simp only [cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    c_norm s.heavy.model,c_sum s.heavy.model,s.corner]
  rw [← tailSum,c_tail,s.corner]
  simp [singleAt]

private theorem cost_min (s : Five Y o r q) (i : I) : 0 ≤ cost Y r q i := by
  by_cases e : i=r
  · subst i
    simp [cost,heavy_c s.heavy,singleAt,s.ne.symm,small,not_le.mpr s.heavy.main]
  by_cases f : i=q
  · subst i
    simp [cost,s.c_q,singleAt,s.ne,small,not_le.mpr s.main]
  simp only [cost,singleAt,ite_eq_right e,ite_eq_right f,mul_zero,sub_zero]
  by_cases hi : 21 ≤ i.val
  · rcases c_tail_sign s.heavy i hi with t|t <;> rw [small,ite_eq_left hi,t] <;> decide
  rw [small,ite_eq_right hi]
  have v := c_even s.heavy.model i
  rcases show c Y i ≤ -2 ∨ 0 ≤ c Y i by omega with a|a <;> nlinarith

theorem nonpos (s : Five Y o r q) (i : I) (hi : i.val < 21) :
    residual Y r q i = 0 ∨ residual Y r q i = -2 ∧ x Y i = -4 := by
  by_cases e : i=r
  · subst i;exact .inl s.res_r
  by_cases f : i=q
  · subst i;exact .inl s.res_q
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => s.cost_min i)).mp
    s.cost_total i (Finset.mem_univ _)
  simp only [cost,singleAt,ite_eq_right e,ite_eq_right f,mul_zero,sub_zero,small,
    ite_eq_right (not_le.mpr hi),zero_mul] at t
  have z : c Y i * (c Y i + 2) = 0 := by linarith only [t]
  simp only [residual,singleAt,ite_eq_right e,ite_eq_right f,mul_zero,sub_zero,add_zero]
  have b := c_big Y i hi
  rcases mul_eq_zero.mp z with a|a <;> omega

theorem outside (s : Five Y o r q) (i : I)
    (a : residual Y r q i = -2) : i.val/7 ≠ r.val/7 := by
  obtain ⟨g,hg⟩ := exists_B s.heavy.main
  have e : part (residual Y r q) g = 0 := by
    have sum (j : I) : ∑ k, B g k * singleAt j k = B g j := by
      simp [singleAt]
    have u (j : I) : B g j * residual Y r q j =
        B g j * c Y j + 4*(B g j*singleAt r j) - 2*(B g j*singleAt q j) := by
      unfold residual;ring
    rw [part]
    simp only [u,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,sum]
    rw [← part,c_part s.heavy.model,s.corner]
    simp [B,hg,s.same]
  have n (j : I) : B g j * residual Y r q j ≤ 0 := by
    by_cases b : j.val/7=g.val
    · rw [B,ite_eq_left b,one_mul]
      rcases s.nonpos j (B_lt b) with a|⟨a,_⟩ <;> omega
    simp [B,b]
  intro t
  have b := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => n j)).mp e i (Finset.mem_univ _)
  rw [B,ite_eq_left (t.trans hg),one_mul,a] at b
  omega

theorem residual_sum (s : Five Y o r q) : ∑ i, residual Y r q i = -2 := by
  simp only [residual,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    c_sum s.heavy.model,s.corner]
  simp [singleAt]

theorem residual_tail (s : Five Y o r q) : tailSum (residual Y r q) = 2 := by
  have e (i : I) : small i * residual Y r q i = small i * c Y i := by
    by_cases a : 21 ≤ i.val
    · rw [s.res_small i a]
    simp [small,a]
  rw [tailSum,Finset.sum_congr rfl (fun i _ => e i),← tailSum,c_tail,s.corner]
  decide

end Five

#print axioms Heavy.five
#print axioms Five.outside

end Archive27.Contrast.Blocks
