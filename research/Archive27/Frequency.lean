import Archive27.Entries

/-!
# Exact line-sum distribution in the normalized frame

The frequency vector is determined by d, the number of defects in
the corner, e, half the number of defects at its double row, and
h, the row mark. Conversely the line sums determine these parameters.
-/
namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq)

variable {Y : Sq 27} {o : Bool}

def evaluate (d e h : ℤ) (f : ℤ → ℤ) : ℤ :=
    (12-2*d-e-h)*f 7 + (9+d+2*e+3*h)*f (-1) + (d-e-3*h)*f (-9) + h*f (-17) +
    (6-d+e)*f 3 + (d-2*e)*f (-5) + e*f (-13)

def distribution (Y : Sq 27) (f : ℤ → ℤ) : ℤ := ∑ i, f (line Y i)

theorem frequency (m : Model Y o) (f : ℤ → ℤ) :
    distribution Y f =
      tally Y 7*f 7 + tally Y (-1)*f (-1) + tally Y (-9)*f (-9) + tally Y (-17)*f (-17) +
      tally Y 3*f 3 + tally Y (-5)*f (-5) + tally Y (-13)*f (-13) := by
  simp only [distribution,tally,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < 21
  · rcases first_options m i hi with t|t|t|t <;> norm_num [t]
  rcases last_options m i (not_lt.mp hi) with t|t|t <;> norm_num [t]

theorem moments (m : Model Y o) :
    distribution Y (fun _ => 1) = 27 ∧
    distribution Y finalLines = 6 ∧
    distribution Y (fun v => finalLines v * v) = 4*cornerSum Y - 126 ∧
    distribution Y (fun v => v) = 16*cornerSum Y - 483 ∧
    distribution Y (fun v => v*v) = 651 := by
  refine ⟨by simp [distribution],?_,?_,?_,?_⟩
  · simp only [distribution,identify m,small_sum]
  · have e (i : I) : finalLines (line Y i) * line Y i =
        4*(small i*x Y i) - 21*small i := by
      rw [identify m]
      by_cases h : 21 ≤ i.val
      · rw [last_sum m _ h,small,ite_eq_left h];ring
      simp [small,h]
    simp only [distribution,e,Finset.sum_sub_distrib,← Finset.mul_sum,small_sum]
    rw [← tailSum,x_tail]
    ring
  · have e (i : I) : line Y i = 4*x Y i + 7 - 28*small i := by
      by_cases h : 21 ≤ i.val
      · rw [last_sum m _ h,small,ite_eq_left h];ring
      rw [first_sum m _ (not_le.mp h),small,ite_eq_right h];ring
    simp only [distribution,e,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,small_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      Fintype.card_fin]
    rw [all,total_x m,x_tail]
    ring
  have e : ∑ i, ∑ j, winner i j = 651 := by decide +kernel
  rw [← m.cols] at e
  simp only [Exact.gram_entry,Matrix.transpose_apply] at e
  rw [Finset.sum_comm] at e
  have step (j : I) : ∑ i, ∑ k, Y k i * Y k j = ∑ k, line Y k * Y k j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,line]
  simp only [step] at e
  rw [Finset.sum_comm] at e
  simpa only [← Finset.mul_sum,distribution,line] using e

theorem formula (m : Model Y o) :
    distribution Y = evaluate (defects Y) ((Corner.amount Y 2 : ℤ) / 2) (rowMark Y) := by
  obtain ⟨a,b,u,v,w⟩ := moments m
  rw [frequency m] at a b u v w
  norm_num [finalLines] at a b u v w
  have d := corner_count m.signs
  have p := heavy_count m
  have q := double_count m
  have t : tally Y 7 = 12-2*(defects Y:ℤ)-((Corner.amount Y 2 : ℤ) / 2)-rowMark Y := by omega
  have f : tally Y (-1) = 9+(defects Y:ℤ)+2*((Corner.amount Y 2 : ℤ) / 2)+3*rowMark Y := by omega
  have g : tally Y (-9) = (defects Y:ℤ)-((Corner.amount Y 2 : ℤ) / 2)-3*rowMark Y := by omega
  have h : tally Y 3 = 6-(defects Y:ℤ)+((Corner.amount Y 2 : ℤ) / 2) := by omega
  have i : tally Y (-5) = (defects Y:ℤ)-2*((Corner.amount Y 2 : ℤ) / 2) := by omega
  have j : tally Y (-13) = (Corner.amount Y 2 : ℤ)/2 := by omega
  funext z
  rw [frequency m,t,f,g,p,h,i,j]
  rfl

theorem parameters {Z : Sq 27} {p : Bool} (m : Model Y o) (n : Model Z p)
    (e : distribution Y = distribution Z) :
    defects Y = defects Z ∧ Corner.amount Y 2 = Corner.amount Z 2 ∧ mark Y = mark Z := by
  have a := (moments m).2.2.2.1
  rw [e,(moments n).2.2.2.1] at a
  have b := corner_count m.signs
  have f := corner_count n.signs
  have v (z : ℤ) : tally Y z = tally Z z :=
    congrFun e (fun u => if u=z then 1 else 0)
  have g := double_count m
  rw [v,double_count n] at g
  have q := (heavy_count m).symm.trans ((v _).trans (heavy_count n))
  refine ⟨by omega,by omega,?_⟩
  unfold rowMark at q
  cases h : mark Y <;> cases k : mark Z <;> simp [h,k] at q ⊢

#print axioms formula
#print axioms parameters

end Archive27.Contrast.Blocks
