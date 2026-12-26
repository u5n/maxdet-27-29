import Archive27.Compression

/-!
# Closed quadruple switches in the two-sided model

A vector with entries in {-1,0,1} and squared length four prescribes
four signed rows. The switch is the orthogonal reflection with this
normal vector. Annihilating the three contrasts keeps their orientation
and both model Grams unchanged. The closure test checks divisibility by
four of each column sum along the signed quadruple.
-/

namespace Archive27.Contrast.Switch
open Matrix
open Exact (Sq Signs gram)

abbrev Axis := Matrix (Fin 27) (Fin 1) ℤ

def A (v : Axis) : Sq 27 := (2:ℤ) • (1 : Sq 27) - v * vᵀ

structure Reflect (Y Z : Sq 27) (v : Axis) : Prop where
  signs : Signs Z
  small : ∀ i, -1 ≤ v i 0 ∧ v i 0 ≤ 1
  square : vᵀ * v = (4:ℤ) • (1 : Sq 1)
  annihilate : F * v = 0
  closed : ∀ j, 4 ∣ (vᵀ * Y) 0 j
  action : (2:ℤ) • Z = A v * Y

/-- A finite sequence of row or column reflections. -/
inductive Reach (Y : Sq 27) : Sq 27 → Prop where
  | start : Reach Y Y
  | rows {X Z : Sq 27} {v : Axis} : Reach Y X → Reflect X Z v → Reach Y Z
  | cols {X Z : Sq 27} {v : Axis} : Reach Y X → Reflect Xᵀ Zᵀ v → Reach Y Z

variable {X Y Z : Sq 27} {o : Bool} {v : Axis}

private def D : Sq 3 := Matrix.of fun i j => if i = j then 3 else -1

set_option maxHeartbeats 16000000 in
private theorem shape : winner = (24:ℤ) • (1 : Sq 27) + Fᵀ * D * F := by
  have h : ∀ p : Fin 27 × Fin 27,
      winner p.1 p.2 = ((24:ℤ) • (1 : Sq 27) + Fᵀ * D * F) p.1 p.2 := by decide +kernel
  exact Matrix.ext (fun i j => h (i,j))

private theorem symmetric (v : Axis) : (A v)ᵀ = A v := by
  simp [A,Matrix.transpose_mul]

private theorem four (h : Reflect Y Z v) : A v * A v = (4:ℤ) • (1 : Sq 27) := by
  have sq : v * vᵀ * (v * vᵀ) = (4:ℤ) • (v * vᵀ) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc vᵀ,h.square,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul]
  simp only [A,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,sq]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem frame (h : Reflect Y Z v) : F * A v = (2:ℤ) • F := by
  rw [A,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,
    h.annihilate,Matrix.zero_mul,sub_zero]

private theorem commute (h : Reflect Y Z v) : A v * winner = winner * A v := by
  have g := congrArg Matrix.transpose (frame h)
  rw [Matrix.transpose_mul,symmetric,Matrix.transpose_smul] at g
  rw [shape,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,g,
    Matrix.mul_assoc (Fᵀ * D) F (A v),frame h,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]

private theorem cancel {m n : ℕ} {U V : Matrix (Fin m) (Fin n) ℤ} {a : ℤ}
    (nz : a ≠ 0) (eq : a • U = a • V) : U = V :=
  Matrix.ext (fun i j => mul_left_cancel₀ nz
    (congrArg (fun P : Matrix (Fin m) (Fin n) ℤ => P i j) eq))

theorem Reflect.preserves (h : Reflect Y Z v) (m : Model Y o) : Model Z o := by
  have tr := congrArg Matrix.transpose h.action
  rw [Matrix.transpose_smul,Matrix.transpose_mul,symmetric] at tr
  have rows : gram Z = winner := by
    apply cancel (show (4:ℤ) ≠ 0 by decide)
    calc
      _ = ((2:ℤ) • Z) * ((2:ℤ) • Zᵀ) := by
        rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
        rfl
      _ = A v * gram Y * A v := by
        rw [h.action,tr,gram,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc Y Yᵀ]
      _ = _ := by
        rw [m.rows,commute h,Matrix.mul_assoc,four h,Matrix.mul_smul,Matrix.mul_one]
  have cols : gram Zᵀ = winner := by
    apply cancel (show (4:ℤ) ≠ 0 by decide)
    calc
      _ = ((2:ℤ) • Zᵀ) * ((2:ℤ) • Z) := by
        rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,gram,Matrix.transpose_transpose]
        rfl
      _ = Yᵀ * (A v * A v) * Y := by
        rw [tr,h.action,Matrix.mul_assoc,← Matrix.mul_assoc (A v),← Matrix.mul_assoc]
      _ = _ := by
        rw [four h,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
        have g := m.cols
        rw [gram,Matrix.transpose_transpose] at g
        rw [g]
  have q : F * Z = T o * F := by
    apply cancel (show (2:ℤ) ≠ 0 by decide)
    rw [← Matrix.mul_smul,h.action,← Matrix.mul_assoc,frame h,Matrix.smul_mul,m.quotient]
  exact ⟨h.signs,rows,cols,q,invariant rows q⟩

theorem Reach.preserves (p : Reach X Y) (m : Model X o) : Model Y o := by
  induction p with
  | start => exact m
  | rows _ h ih => exact h.preserves ih
  | cols _ h ih =>
      simpa only [Matrix.transpose_transpose,Bool.not_not] using
        (h.preserves ih.transpose).transpose

#print axioms Reach.preserves

end Archive27.Contrast.Switch
