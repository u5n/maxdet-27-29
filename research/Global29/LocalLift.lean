import Global29.LocalDiag
import Upper29.Place

/-!
# Appending a rational Schur pivot to an arbitrary placed principal block

For a positive definite Gram each pivot is the ratio of successive
integer determinants. Multiplying numerator and denominator by the
denominator leaves one integer product to evaluate.
-/
namespace Global29.Local
open Global27 Matrix Exact Upper29
open Order27 (liftQ liftQ_pd liftQ_det face face_pd face_det RationalGram)

variable {α : Type} {G : Sq 29} {S : Set29}
    {A : Matrix α α ℤ} {f : α → I} {d : ℕ} {j : I} {C : Witt} {t : Fin 4}

def extend (f : α → I) (j : I) : α ⊕ Unit → I := Sum.elim f (fun _ => j)

def extra (G : Sq 29) (f : α → I) (j : I) :=
  G.submatrix (extend f j) (extend f j)

theorem placed (a : Place G S A f) (free : j ∉ S) :
    Place G (insert j S) (extra G f j) (extend f j) := by
  have no (i : α) : f i ≠ j := fun e => free (e ▸ a.mem i)
  refine ⟨?_,?_,fun _ _ => rfl⟩
  · rintro (i|⟨⟩) (k|⟨⟩) eq
    · exact congrArg Sum.inl (a.inj eq)
    · exact (no i eq).elim
    · exact (no k eq.symm).elim
    rfl
  intro k
  rw [Finset.mem_insert,a.range]
  constructor
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨.inr (),rfl⟩
    exact ⟨.inl i,rfl⟩
  rintro ⟨i|⟨⟩,rfl⟩
  · exact .inr ⟨_,rfl⟩
  exact .inl rfl

theorem face_eq (a : Place G S A f) (c : Candidate G d) (j : I) :
    liftQ (extra G f j) =
      face (liftQ A) (fun i => (G (f i) j:ℚ)) (G j j) := by
  ext i k
  rcases i with i|⟨⟩ <;> rcases k with k|⟨⟩
  · exact congrArg Int.cast (a.cell i k)
  · rfl
  · change (G j (f k):ℚ) = (G (f k) j:ℚ)
    exact congrArg Int.cast (congrArg (fun M : Sq 29 => M (f k) j) c.sym)
  rfl

variable [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem pos (a : Place G S A f) (c : Candidate G d) : (liftQ A).PosDef := by
  have eq : liftQ A = (liftQ G).submatrix f f :=
    Matrix.ext fun i k => congrArg Int.cast (a.cell i k).symm
  rw [eq]
  exact (liftQ_pd c.pd).submatrix a.inj

theorem grow (a : Place G S A f) (c : Candidate G d) (free : j ∉ S)
    (cert : C.Certificate (liftQ A) t) :
    C.Certificate (liftQ (extra G f j))
      (t + C.eval ((vol G S).toNat * (vol G (insert j S)).toNat)) := by
  have b := placed a free
  let x := fun i => (G (f i) j:ℚ)
  let y := (G j j:ℚ)
  have u := pos a c
  have v := pos b c
  rw [face_eq a c] at v ⊢
  have w := cert.bordered u x ((face_pd u x y).mp v)
  have pn : 0 < (vol G (insert j S)).toNat := by have := vol_pos c.pd (insert j S);omega
  have pd : 0 < (vol G S).toNat := by have := vol_pos c.pd S;omega
  have div : (y - Order27.q (liftQ A) x x) * ((vol G S).toNat : ℚ) =
      ((vol G (insert j S)).toNat : ℚ) := by
    rw [← Int.cast_natCast (vol G S).toNat,← Int.cast_natCast (vol G (insert j S)).toNat,
      Int.toNat_of_nonneg (vol_pos c.pd S).le,Int.toNat_of_nonneg (vol_pos c.pd _).le,
      a.det,b.det,← liftQ_det,← liftQ_det,face_eq a c,face_det u,mul_comm]
  rw [C.mark_repr pn pd div,mul_comm (vol G (insert j S)).toNat] at w
  exact w

theorem entire (a : Place G Finset.univ A f) (c : Candidate G d)
    (cert : C.Certificate (liftQ A) t) : t=0 := by
  let e : α ≃ I := Equiv.ofBijective f ⟨a.inj,fun k => (a.range k).mp (Finset.mem_univ _)⟩
  apply cert.zero
  obtain ⟨X,rfl⟩ := c.integral
  refine ⟨(liftQ X).submatrix e e,?_⟩
  have eq : liftQ A = (liftQ (gram X)).submatrix e e :=
    Matrix.ext (fun i k => congrArg Int.cast (a.cell i k).symm)
  change liftQ A = (liftQ X).submatrix e e * (liftQ X)ᵀ.submatrix e e
  rw [eq,gram,lift_prod,submatrix_mul_equiv]
  rfl

#print axioms grow
#print axioms entire
end Global29.Local
