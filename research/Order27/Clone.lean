import Order27.Orbit
import Order27.Stability

/-! # An improving one-vertex move at every inconsistent three-edge

With t a lower bound on the inverse quadratic separation of the
two columns, the better copy has score at least S/(1-t/48) − 12t.
The proof only needs a bound on the smaller of the two column energies.
-/
namespace Order27.Extensions
open Matrix

def jump (h : ℚ) := advance (1/80) (5120/9) h

theorem jump_mono {h k : ℚ} (le : h ≤ k) : jump h ≤ jump k :=
  advance_mono (by norm_num) le

theorem jump_improves {h : ℚ} (large : low ≤ h) : h < jump h := by
  unfold low at large
  unfold jump advance
  linarith only [large]

theorem copy_lower {A C b t : ℚ} (a : A < 3) (order : A ≤ C)
    (ht : 0 ≤ t) (small : t ≤ 48) (gap : t ≤ A+C-2*b) :
    score 27 A C b 3 ≤ (1-t/48)*(score 27 A A A 3 + 12*t) := by
  have x := mul_nonneg (show 0 ≤ 24-t/2 by linarith only [small]) (sub_nonneg.mpr order)
  have y := mul_nonneg (show 0 ≤ 3-A+t/2 by linarith only [a,ht]) (sub_nonneg.mpr gap)
  unfold score
  linarith only [x,y,sq_nonneg (A-b-t/2)]

theorem copy_jump {A C b : ℚ} (a : A < 3) (order : A ≤ C) (gap : 16/27 ≤ A+C-2*b) :
    jump (score 27 A C b 3) ≤ score 27 A A A 3 := by
  have e := copy_lower a order (by norm_num) (by norm_num) gap
  unfold jump advance
  linarith only [e]

variable {ι : Type} [DecidableEq ι] {G B : Mat ι} {i j a b : ι} {x y : ι → ℚ}

def clone (G : Mat ι) (i j : ι) : Mat ι := Matrix.of (fun k l =>
  if k = j then (if l = j then 27 else if l = i then 3 else G i l)
  else if l = j then (if k = i then 3 else G k i) else G k l)

theorem front_clone (G : Mat ι) (i j : ι) : front (clone G i j) j = front G j := by
  ext k l
  change clone G i j k l = G k l
  simp [clone,k.property,l.property]

theorem clone_block (r : Relax 27 G) (ij : i ≠ j)
    (ab : (a=i ∧ b=j) ∨ (a=j ∧ b=i)) :
    (clone G a b).submatrix (twoEquiv ij) (twoEquiv ij) =
      pair (core G i j) (profile G i j a) (profile G i j a) 27 3 := by
  ext (k|k) (l|l)
  · change clone G a b k l = G k l
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [clone,k.property.1,k.property.2,l.property.1,l.property.2]
  · fin_cases l
    · change clone G a b k i = G k a
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [clone,ij,k.property.1,k.property.2]
    · change clone G a b k j = G k a
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [clone,ij.symm,k.property.1,k.property.2]
  · fin_cases k
    · change clone G a b i l = G l a
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [clone,ij,l.property.1,l.property.2] <;> exact mirror r.pd _ _
    · change clone G a b j l = G l a
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp [clone,ij.symm,l.property.1,l.property.2] <;> exact mirror r.pd _ _
  · fin_cases k <;> fin_cases l
    · change clone G a b i i = 27
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [clone,ij,r.diag]
    · change clone G a b i j = 3
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [clone,ij,ij.symm]
    · change clone G a b j i = 3
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [clone,ij,ij.symm]
    · change clone G a b j j = 27
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [clone,ij.symm,r.diag]

variable [Fintype ι]

theorem better_side (r : Relax 27 B) (hx : ∀ k, Residue (x k))
    (hy : ∀ k, Residue (y k)) (p : High (pair B x y 27 3)) (ne : x ≠ y) :
    let good (z : ι → ℚ) := Relax 27 (pair B z z 27 3) ∧
      jump (level (pair B x y 27 3)) ≤ level (pair B z z 27 3)
    good x ∨ good y := by
  have ht := (high_frame r p).mean_lt
  have d := mismatch r hx hy ne
  simp only [level_pair r.pd]
  rcases le_total (q B x x) (q B y y) with le|le
  · have lt : q B x x < 3 := by linarith only [ht,le]
    exact .inl ⟨copy_ok (by decide) r hx lt,
      advance_scaled (level_pos r.pd).le (core_level r p) (by norm_num) (by norm_num)
        (copy_jump lt le d)⟩
  · have lt : q B y y < 3 := by linarith only [ht,le]
    right
    refine ⟨copy_ok (by decide) r hy lt, ?_⟩
    rw [show score 27 (q B x x) (q B y y) (q B x y) 3 =
        score 27 (q B y y) (q B x x) (q B x y) 3 by rw [score,score,mul_comm]]
    rw [add_comm] at d
    exact advance_scaled (level_pos r.pd).le (core_level r p) (by norm_num) (by norm_num)
        (copy_jump lt le d)

theorem better_clone (p : High G) (ij : i ≠ j) (e : G i j = 3)
    (ne : profile G i j i ≠ profile G i j j) :
    ∃ a b, ((a=i ∧ b=j) ∨ (a=j ∧ b=i)) ∧
      Relax 27 (clone G a b) ∧ jump (level G) ≤ level (clone G a b) := by
  let B := core G i j
  let v := profile G i j
  have matchG : G.submatrix (twoEquiv ij) (twoEquiv ij) = pair B (v i) (v j) 27 3 := by
    rw [two_block p.pd ij (p.diag i) (p.diag j),e,Nat.cast_ofNat]
  have h := p.reindex (twoEquiv ij)
  rw [matchG] at h
  have l {a b : ι} (ab : (a=i ∧ b=j) ∨ (a=j ∧ b=i))
      (good : Relax 27 (pair B (v a) (v a) 27 3) ∧
        jump (level (pair B (v i) (v j) 27 3)) ≤ level (pair B (v a) (v a) 27 3)) :
      Relax 27 (clone G a b) ∧ jump (level G) ≤ level (clone G a b) := by
    have eq := clone_block p.toRelax ij ab
    have orb : Orbit (clone G a b) (pair B (v a) (v a) 27 3) := ⟨_,eq⟩
    refine ⟨orb.symm.relax good.1,?_⟩
    rw [← level_reindex G (twoEquiv ij),matchG,← level_reindex (clone G a b) (twoEquiv ij),eq]
    exact good.2
  rcases better_side (p.toRelax.core i j) (p.toRelax.column₁ i j) (p.toRelax.column₂ i j)
    h ne with left|right
  · exact ⟨i,j,.inl ⟨rfl,rfl⟩,l (.inl ⟨rfl,rfl⟩) left⟩
  · exact ⟨j,i,.inr ⟨rfl,rfl⟩,l (.inr ⟨rfl,rfl⟩) right⟩

end Order27.Extensions
