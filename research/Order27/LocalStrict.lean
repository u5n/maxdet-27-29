import Order27.LocalSquares
import Order27.LocalBlock

/-! # Strictness of the exact Ehlich value below order 511
For positive h, a rational square factorization of a maximizing matrix
would force its unscaled integer determinant to be a square. Only orders
91, 147 and 399 survive below 511. Characters at 11, 3 and 11 respectively
rule them out. The result applies to the exact discrete maximum, including
nonuniform shapes. -/
namespace Order27.Balance
open Matrix
variable {h : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

theorem full_cast (h : ℕ) : (fullMax h:ℚ) = bound h := by
  simp [fullMax,bound]

theorem equality_square (p : RationalGram G) (eq : G.det = bound h) :
    ∃ y : ℕ, y^2 = fullMax h := by
  obtain ⟨X,f⟩ := p
  rw [f,det_mul,det_transpose,← sq,← full_cast] at eq
  refine ⟨X.det.num.natAbs,?_⟩
  simpa [Int.natAbs_pow] using congrArg (fun x : ℚ => x.num.natAbs) eq

theorem equality_local (hh : 0 < h) (size : Fintype.card ι = 4*h+3)
    (r : Relax (4*h+3) G) (p : RationalGram G) (eq : G.det = bound h) :
    ∃ k, Wins h k ∧ ∀ C : Local.Character, C.blockMark h (shape (4*h+3) k) = 0 := by
  obtain ⟨k,w,e,a⟩ := (equality_iff hh size r).mp eq
  obtain ⟨b,_,v⟩ := wins_bounds hh w
  refine ⟨k,w,fun C => C.block_obstruction hh (shape_fits b v)
    (shape_sum (4*h+3) b).le ?_⟩
  rw [← a]
  exact p.reindex e

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
theorem three_failures :
    Local.eleven.blockMark 22 (shape 91 7) ≠ 0 ∧
    Local.three.blockMark 36 (shape 147 7) ≠ 0 ∧
    Local.eleven.blockMark 99 (shape 399 7) ≠ 0 := by decide +kernel

theorem equality_lower_order (hh : 0 < h) (size : Fintype.card ι = 4*h+3)
    (r : Relax (4*h+3) G) (p : RationalGram G) (eq : G.det = bound h) :
    511 ≤ 4*h+3 := by
  by_contra! small
  obtain ⟨y,t⟩ := equality_square p eq
  obtain ⟨k,w,b⟩ := equality_local hh size r p eq
  have a := square_orders hh small t
  have n : k = 7 := by
    unfold Wins count at w
    split_ifs at w <;> omega
  subst k
  rcases a with rfl|rfl|rfl
  · exact three_failures.1 (b Local.eleven)
  · exact three_failures.2.1 (b Local.three)
  · exact three_failures.2.2 (b Local.eleven)

/-- Strictness requires only a rational square Gram factorization. -/
theorem rational_strict (hh : 0 < h) (small : 4*h+3 < 511)
    (size : Fintype.card ι = 4*h+3) (r : Relax (4*h+3) G) (p : RationalGram G) :
    G.det < bound h :=
  lt_of_le_of_ne (relaxed_bound hh size r)
    (fun eq => small.not_ge (equality_lower_order hh size r p eq))

theorem sign_strict (hh : 0 < h) (small : 4*h+3 < 511)
    {X : Exact.Sq (4*h+3)} (s : Exact.Signs X) : X.det.natAbs^2 < fullMax h := by
  have l : X.det.natAbs^2 ≤ fullMax h := sign_bound hh s
  apply lt_of_le_of_ne l
  intro eq
  obtain ⟨Y,y,e,n⟩ := Exact.normalise ⟨2*h+1,by omega⟩ X s
  rw [← e] at eq
  have z : Y.det ≠ 0 := by
    intro a
    have u := winner_fits hh
    have p : 0 < maximum h := Nat.sub_pos_of_lt (partSum_lt hh u (winner_sum hh).le)
    have v : 0 < fullMax h := by unfold fullMax;positivity
    simp [a] at eq
    exact v.ne eq
  have c := Exact.candidate y n z
  have r := liftQ_relax c.pd c.diag (fun i j _ => by have := c.residue i j;omega)
  have p : RationalGram (liftQ (Exact.gram Y)) := by
    refine ⟨liftQ Y,?_⟩
    ext i j
    simp only [Exact.gram,liftQ_apply,Matrix.mul_apply,transpose_apply,Int.cast_sum,Int.cast_mul]
  have u := rational_strict hh small (Fintype.card_fin _) r p
  rw [liftQ_det,c.square,← full_cast] at u
  have v : Y.det.natAbs^2 < fullMax h := by exact_mod_cast u
  exact v.ne eq

end Order27.Balance
