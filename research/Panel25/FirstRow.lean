import Panel25.Aligned
import Panel25.Flip

namespace Panel25.Aligned
open Exact Matrix Panel26
variable {X : Sq 29} {T : SetN 29} {i j l : I} {p q r x : Row}
variable (g : Aligned X T j p q r l)
include g

theorem dist (s : Signed x) (f : Flip j l p x) (hi : i ∈ T) :
    z X j x i = -(p l * X i l) := by
  have a := f.equation (X i)
  rw [dotProduct_comm x _,dotProduct_comm p _,g.finish.xp i hi,g.full.column i hi,
    mul_one,zero_add] at a
  have b := g.full.two_z s hi
  linarith only [a,b]

theorem level (s : Signed x) (f : Flip j l p x) (sx : x j = -1) :
    height X T j x = 78 - 4 * count X T p l := by
  have k := g.weighted (fun _ => 1)
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul,g.full.size] at k
  have e : ∑ i ∈ T, z X j x i = -(p l * ∑ i ∈ T, X i l) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ hi => g.dist s f hi
  rw [height,sx,e,count]
  norm_num at k
  linarith only [k]

theorem nonzero (t : Tail X T x) (f : Flip j l p x) (sx : x j = -1) :
    1 ≤ count X T p l := by
  obtain ⟨i,hi,b⟩ := t.broken
  have d := g.full.two_z t.signed hi
  rw [g.dist t.signed f hi,sx] at d
  have e : p l * X i l = 1 := by
    rcases g.factor i with q|q
    · exact q
    exact False.elim (b (.inl (by omega)))
  have k : 0 < (selected X T p l).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,e⟩⟩
  unfold count
  omega

theorem canonical (t : Tail X T x) (f : Flip j l p x) (sx : x j = -1)
    (a : coeff p x = 13) : proj X T j p q r x = Box.X (count X T p l) := by
  have rev : p l * p l = 1 := pm_sq (g.finish.sp l g.fresh)
  have u := f.equation q
  have v := f.equation r
  rw [g.finish.pq,g.finish.zq,g.ql,← g.finish.aq.two t.signed] at u
  rw [g.finish.pr,g.finish.zr,g.rl,← g.finish.ar.two t.signed] at v
  have b : coeff q x = -1 := by linarith only [u,rev]
  have c : coeff r x = -1 := by linarith only [v,rev]
  rw [proj,a,b,c,g.level t.signed f sx]
  rfl

theorem mode (t : Tail X T x) (f : Flip j l p x) (sx : x j = -1)
    (a : coeff p x = 13) (big : 39326 < (proj X T j p q r x).N) :
    count X T p l ∈ Box.modes := by
  have pos := g.nonzero t f sx
  have bd : count X T p l ≤ 25 := by
    have l := Finset.card_le_card (Finset.filter_subset (fun i => p l * X i l = 1) T)
    rw [g.full.size] at l
    unfold count selected
    omega
  rw [g.canonical t f sx a] at big
  simp only [Box.X,V.N,V.ip] at big
  have lim : count X T p l ≤ 5 := by
    by_contra! ne
    have q : 6 ≤ count X T p l := by omega
    nlinarith only [big,q,mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr bd)]
  simp only [Box.modes,List.mem_cons,List.not_mem_nil]
  omega

end Panel25.Aligned
