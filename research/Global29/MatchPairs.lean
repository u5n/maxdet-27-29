import Global29.MatchPoints

/-!
# The pair check is necessary on a matching
-/
namespace Global29.Matching
open Matrix Global29.Complement
variable {Y : Array29} {j k : Index}

theorem uv_symm (Y : Array29) (j k) : uv Y j k = uv Y k j :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
theorem vv_symm (Y : Array29) (j k) : vv Y j k = vv Y k j :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem parity0 (a : Frame Y) (j k)
    (h : (point Y j).k = 0 ∨ (point Y k).k = 0) :
    uv Y j k = 0 ∧ 2 ∣ vv Y j k-(12-(point Y j).k-(point Y k).k) := by
  rcases h with h|h
  · exact a.low h k
  rw [uv_symm,vv_symm,sub_right_comm]
  exact a.low h j

private theorem parity12 (a : Frame Y) (j k)
    (h : (point Y j).k = 12 ∨ (point Y k).k = 12) :
    vv Y j k = 0 ∧ 2 ∣ uv Y j k-((point Y j).k+(point Y k).k-12) := by
  rcases h with h|h
  · exact a.high h k
  rw [uv_symm,vv_symm,add_comm]
  exact a.high h j

theorem Frame.test (a : Frame Y) (ne : j ≠ k) :
    Point.check (point Y j) (point Y k) (sv Y j k) = true := by
  obtain ⟨t,area⟩ := integral_area a.gram j k
  rw [a.diag j,a.diag k] at area
  have expr := expansion Y j k
  rw [ite_eq_right ne,zero_add] at expr
  unfold Matching.height at expr
  unfold Point.check Point.refinePair
  split
  · rename_i h
    obtain ⟨z,d⟩ := parity0 a j k h
    apply norm_test (a.nonneg j) (a.nonneg k) (by decide) (by norm_num) _ area
    dsimp
    omega
  split
  · rename_i h
    obtain ⟨z,d⟩ := parity12 a j k h
    apply norm_test (a.nonneg j) (a.nonneg k) (by decide) (by norm_num) _ area
    dsimp
    omega
  apply norm_test (a.nonneg j) (a.nonneg k) (by decide) (by norm_num) _ area
  dsimp
  omega

private theorem triple {x y z X Y Z : ℤ} (a : PM x) (b : PM y) (c : PM z)
    (A : PM X) (B : PM Y) (C : PM Z)
    (lo : x+y+z=1 ∨ x+y+z=3) (hi : X+Y+Z=1 ∨ X+Y+Z=3) :
    x*X+y*Y+z*Z = (if x+y+z=3 then (if X+Y+Z=3 then 3 else 1)
      else (if X+Y+Z=3 then 1 else 3)) ∨
    (x+y+z ≠ 3 ∧ X+Y+Z ≠ 3 ∧ x*X+y*Y+z*Z = -1) := by
  revert lo hi
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;>
    rcases A with rfl|rfl <;> rcases B with rfl|rfl <;> rcases C with rfl|rfl <;>
    decide

theorem Frame.compatible (a : Frame Y) (ne : j ≠ k) :
    Point.pair (point Y j) (point Y k) = true := by
  have lo := a.height j
  have hi := a.height k
  have b := a.test ne
  simp only [Point.pair,point,sv,Fin.sum_univ_three] at b lo hi ⊢
  rcases triple (a.signs 0 j) (a.signs 1 j) (a.signs 2 j) (a.signs 0 k)
    (a.signs 1 k) (a.signs 2 k) lo hi with e|⟨l,r,e⟩
  · rw [e] at b
    split <;> rename_i gl <;> split <;> rename_i gr <;> simp [gl,gr] at b ⊢ <;> simp [b]
  rw [e] at b
  simp [l,r,b]

#print axioms Frame.compatible
end Global29.Matching
