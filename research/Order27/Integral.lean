import Order27.Extremum

/-! # Passage to integer matrices and to the existing sign-matrix interfaces

Positive definiteness over the integers implies rational positive
definiteness by induction on a principal deletion, without any
factorization assumption.
-/
namespace Order27
open Matrix
variable {ι : Type} {A : Matrix ι ι ℤ}

def liftQ (A : Matrix ι ι ℤ) : Mat ι := A.map (Int.castRingHom ℚ)

@[simp] theorem liftQ_apply (i j : ι) : liftQ A i j = (A i j : ℚ) := rfl

variable [Fintype ι] [DecidableEq ι]

theorem liftQ_det (A : Matrix ι ι ℤ) : (liftQ A).det = (A.det : ℚ) :=
  ((Int.castRingHom ℚ).map_det A).symm

theorem liftQ_pd (p : A.PosDef) : (liftQ A).PosDef := by
  generalize card : Fintype.card ι = k
  induction k generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp card
    have eq : liftQ A = 1 := by ext i; exact isEmptyElim i
    rw [eq]
    exact PosDef.one
  | succ k ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    let G := liftQ A
    have d := drop_card i
    have prev : (front G i).PosDef :=
      ih (ι:=Drop i) (p.submatrix Subtype.val_injective) (by omega)
    have dec : G.submatrix (oneEquiv i) (oneEquiv i) =
        face (front G i) (tailCol G i) (G i i) := by
      ext (s|⟨⟩) (t|⟨⟩)
      · rfl
      · rfl
      · change ((A i t : ℤ) : ℚ) = (A t i : ℚ)
        have eq : A i t = A t i := by simpa using p.isHermitian.apply t i
        rw [eq]
      · rfl
    have full : 0 < G.det := by
      rw [show G = liftQ A from rfl,liftQ_det]
      exact_mod_cast p.det_pos
    rw [← det_submatrix_equiv_self (oneEquiv i) G, dec, face_det prev] at full
    have up := (face_pd prev _ _).mpr (pos_of_mul_pos_right full prev.det_pos.le)
    rw [← dec] at up
    have back := up.submatrix (oneEquiv i).symm.injective
    rw [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id] at back
    exact back

theorem liftQ_relax {n : ℕ} (p : A.PosDef) (diag : ∀ i, A i i = n)
    (off : ∀ i j, i ≠ j → 4 ∣ A i j + 1) : Relax n (liftQ A) :=
  ⟨liftQ_pd p,fun i => by simp [diag],fun i j ij => ⟨A i j,rfl,off _ _ ij⟩⟩

/-- Direct matrix bound for the full order-27 integer relaxation. -/
theorem integer_bound (size : Fintype.card ι = 27) (p : A.PosDef)
    (diag : ∀ i, A i i = 27) (off : ∀ i j, i ≠ j → 4 ∣ A i j + 1) :
    A.det ≤ (4:ℤ)^26 * 41939062234274385100800 := by
  have r := liftQ_relax (n:=27) p diag off
  have hi := r.upper27 size
  rw [liftQ_det,U] at hi
  exact_mod_cast hi

variable {G : Exact.Sq 27} {d k : ℕ}

theorem candidate_relax (c : Exact.Candidate G d) : Relax 27 (liftQ G) :=
  liftQ_relax c.pd c.diag (fun i j _ => by have := c.residue i j; omega)

theorem candidate_det (c : Exact.Candidate G (2^26*k)) :
    (liftQ G).det = (4:ℚ)^26 * (k:ℚ)^2 := by
  rw [liftQ_det,c.square]
  push_cast
  ring

theorem candidate_bound (c : Exact.Candidate G (2^26*k)) : k ≤ 204790288427 := by
  have hi := (candidate_relax c).upper27 (Fintype.card_fin _)
  rw [candidate_det c,U] at hi
  by_contra! big
  have lo : (204790288428:ℚ)^2 ≤ (k:ℚ)^2 := by
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt big) _
  norm_num at hi lo
  linarith only [hi,lo]

theorem upper_of_candidate {b : ℕ}
    (bound : ∀ {A : Exact.Sq 27} {t : ℕ}, Exact.Candidate A (2^26*t) → t ≤ b) :
    Exact.Upper 27 (2^26*b) := by
  intro X signs
  by_contra! big
  obtain ⟨Y,sy,eq,norm⟩ := Exact.normalise (by decide) X signs
  rw [← eq] at big
  obtain ⟨k,gt,valk⟩ := Exact.step_above sy b big
  have nz : Y.det ≠ 0 := by intro e; rw [e] at big; omega
  have c := Exact.candidate sy norm nz
  rw [valk] at c
  exact gt.not_ge (bound c)

theorem upper_ehlich : Exact.Upper 27 (2^26*204790288427) :=
  upper_of_candidate candidate_bound

end Order27
