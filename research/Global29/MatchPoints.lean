import Global29.MatchModel

/-!
# Type and residue constraints for the matching

The all-zero and all-active cases of either half of a pair determine the
parity of the dot product in the other half. These sharpen the norm test
at the two ends k = 0 and k = 12.
-/
namespace Global29.Matching
open Matrix Global29.Complement

def PM (x : ℤ) := x = 1 ∨ x = -1

def Ternary (x : ℤ) := x = 0 ∨ PM x

structure Frame (Y : Array29) : Prop where
  gram : Y*Yᵀ=model
  pair : ∀ i j, (PM (Y (u i) j) ∧ Y (v i) j=0) ∨ (Y (u i) j=0 ∧ PM (Y (v i) j))
  signs : ∀ i j, PM (Y (s i) j)
  height : ∀ j, (point Y j).h=1 ∨ (point Y j).h=3

variable {Y : Array29} {j k : Index}

theorem Frame.half (a : Frame Y) (i j) :
    Ternary (Y (u i) j) ∧ Ternary (Y (v i) j) ∧
    Y (u i) j * Y (u i) j + Y (v i) j * Y (v i) j = 1 := by
  rcases a.pair i j with ⟨h|h,g⟩ | ⟨h,g|g⟩ <;> norm_num [Ternary,PM,h,g]

theorem Frame.sum_v (a : Frame Y) (j) : vv Y j j = 12-(point Y j).k := by
  rw [eq_sub_iff_add_eq']
  change uv Y j j + vv Y j j = _
  rw [uv,vv,← Finset.sum_add_distrib]
  simp [fun i => (a.half i j).2.2]

theorem Frame.sum_s (a : Frame Y) (j) : sv Y j j = 3 := by
  have p (i) : Y (s i) j * Y (s i) j = 1 := by
    rcases a.signs i j with h|h <;> norm_num [h]
  simp [sv,p]

theorem Frame.diag (a : Frame Y) (j) : block Y j j = (point Y j).norm := by
  rw [expansion,ite_eq_left rfl,a.sum_v,a.sum_s]
  simp only [Matching.height,Point.norm,point]
  ring

theorem Frame.nonneg (a : Frame Y) (j) : 0 ≤ (point Y j).norm := by
  rw [← a.diag]
  exact Complement.nonneg (solve a.gram) (by decide) _

theorem Frame.mem (a : Frame Y) (j) : point Y j ∈ Point.candidates := by
  apply Point.in_candidates _ _ _ _ _ (a.height j) (a.nonneg j)
  · change 0 ≤ ∑ i, Y (u i) j * Y (u i) j
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  · have nn : 0 ≤ vv Y j j := by
      unfold vv
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    rw [a.sum_v j] at nn
    omega
  · change -(∑ i, Y (u i) j * Y (u i) j) ≤ ∑ i, Y (u i) j
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases (a.half i j).1 with h|h|h <;> norm_num [h]
  · change (∑ i, Y (u i) j) ≤ ∑ i, Y (u i) j * Y (u i) j
    apply Finset.sum_le_sum
    intro i _
    rcases (a.half i j).1 with h|h|h <;> norm_num [h]
  · change 2 ∣ (∑ i, Y (u i) j) + ∑ i, Y (u i) j * Y (u i) j
    rw [← Finset.sum_add_distrib]
    apply Finset.dvd_sum
    intro i _
    rcases (a.half i j).1 with h|h|h <;> norm_num [h]

private theorem vanish {x : Fin 12 → ℤ} (z : (∑ i, x i * x i) = 0) (i) : x i = 0 := by
  have b := Finset.single_le_sum (f:=fun j => x j*x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  rw [z] at b
  nlinarith [sq_nonneg (x i)]

private theorem parity {x y : Fin 12 → ℤ}
    (a : ∀ i, PM (x i)) (b : ∀ i, Ternary (y i)) :
    2 ∣ (∑ i, x i*y i) - ∑ i, y i*y i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rcases a i with h|h <;> rcases b i with g|g|g <;> norm_num [h,g]

theorem Frame.low (a : Frame Y) (z : (point Y j).k = 0) (k) :
    uv Y j k = 0 ∧ 2 ∣ vv Y j k - (12-(point Y j).k-(point Y k).k) := by
  have zero : ∀ i, Y (u i) j = 0 := vanish (x:=fun i => Y (u i) j) z
  have full (i) : PM (Y (v i) j) := by
    rcases a.pair i j with h|h
    · have := h.1
      simp [zero,PM] at this
    exact h.2
  rw [z,sub_zero,← a.sum_v]
  exact ⟨by simp [uv,zero],parity full (fun i => (a.half i k).2.1)⟩

theorem Frame.high (a : Frame Y) (z : (point Y j).k = 12) (k) :
    vv Y j k = 0 ∧ 2 ∣ uv Y j k - ((point Y j).k+(point Y k).k-12) := by
  have zero : ∀ i, Y (v i) j = 0 :=
    vanish (x:=fun i => Y (v i) j) ((a.sum_v j).trans (by rw [z,sub_self]))
  have full (i) : PM (Y (u i) j) := by
    rcases a.pair i j with h|h
    · exact h.1
    have := h.2
    simp [zero,PM] at this
  rw [z,add_comm,add_sub_cancel_right]
  exact ⟨by simp [vv,zero],parity full (fun i => (a.half i k).1)⟩

end Global29.Matching
