import Order27.BalanceWinners
import Order27.Integral
import Order27.Orbit

/-! # Ehlich's sharp relaxation for full orders 4h+3, h positive

For order seven the maximizing shape has five parts. Order eleven
has two maximizing shapes, with five or six parts. Orders fifteen
through fifty-nine have six, and every order from sixty-three on
has seven. All these shapes are balanced.
-/
namespace Order27.Balance
open Matrix Exact.Blocks
open Extensions (Orbit)
variable {h k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {G : Mat ι}

/-- Normalized determinant of the relaxation maximum. -/
def maximum (h : ℕ) := value h (winner h)

/-- Unscaled determinant of the relaxation maximum. -/
def bound (h : ℕ) : ℚ := (4:ℚ)^(4*h+2) * maximum h

theorem bound_eq (hh : 0 < h) :
    4*bound h = (4:ℚ)^(4*h+3)*(h:ℚ)^(4*h+3)*index h (winner h) := by
  rw [bound,maximum,value_formula hh (winner_fits hh) (winner_sum hh).le,
    normalized hh (winner_fits hh),winner_sum hh,
    show 4*h+3 = (4*h+2)+1 from rfl,pow_succ (4:ℚ)]
  ring

theorem model_peak (hh : 0 < h) (w : Wins h k) :
    Relax (4*h+3) (model h (shape (4*h+3) k)) ∧
      (model h (shape (4*h+3) k)).det = bound h := by
  obtain ⟨a,_,b⟩ := wins_bounds hh w
  have v := shape_fits a b
  have s := shape_sum (4*h+3) a
  obtain ⟨r,t⟩ := realization hh v s.le
  refine ⟨r,mul_left_cancel₀ (show (4:ℚ) ≠ 0 by norm_num) ?_⟩
  rw [t,bound_eq hh,value_formula hh v s.le,normalized hh v,s,winning_value hh w,mul_assoc]

theorem peak_shape (hh : 0 < h) (size : Fintype.card ι = 4*h+3)
    (p : Peak (4*h+3) G) :
    ∃ k, Wins h k ∧ Orbit G (model h (shape (4*h+3) k)) := by
  obtain ⟨L,v,t,⟨e,q⟩,_,a⟩ := represented hh p size
  obtain ⟨w,s⟩ := a.unique hh v t
  refine ⟨L.length,w,?_⟩
  have o : Orbit G (model h L) := ⟨e,q⟩
  exact (congrArg (fun M => Orbit G (model h M)) s).mp o

theorem relaxed_bound (hh : 0 < h) (size : Fintype.card ι = 4*h+3)
    (r : Relax (4*h+3) G) : G.det ≤ bound h := by
  obtain ⟨A,p⟩ := peak_exists r
  obtain ⟨k,w,o⟩ := peak_shape hh size p
  exact (p.largest G r).trans_eq (o.det.trans (model_peak hh w).2)

theorem equality_iff (hh : 0 < h) (size : Fintype.card ι = 4*h+3)
    (r : Relax (4*h+3) G) :
    G.det = bound h ↔ ∃ k, Wins h k ∧ Orbit G (model h (shape (4*h+3) k)) := by
  constructor
  · intro eq
    exact peak_shape hh size ⟨r,fun _ q => (relaxed_bound hh size q).trans_eq eq.symm⟩
  · rintro ⟨k,w,o⟩
    exact o.det.trans (model_peak hh w).2

/-- The numerical bound is attained in the arithmetic relaxation. -/
theorem sharp (hh : 0 < h) :
    (∀ G : Mat (Fin (4*h+3)), Relax (4*h+3) G → G.det ≤ bound h) ∧
    (∃ G : Mat (Fin (4*h+3)), Relax (4*h+3) G ∧ G.det = bound h) := by
  refine ⟨fun _ r => relaxed_bound hh (Fintype.card_fin _) r,?_⟩
  have w : Wins h (count h) := .inl rfl
  obtain ⟨r,t⟩ := model_peak hh w
  let e : Fin (4*h+3) ≃ Fin (winner h).sum := finCongr (winner_sum hh).symm
  exact ⟨_,r.restrict e.injective,(det_submatrix_equiv_self e _).trans t⟩

theorem integral_bound {A : Matrix ι ι ℤ} (hh : 0 < h)
    (size : Fintype.card ι = 4*h+3) (p : A.PosDef)
    (diag : ∀ i, A i i = ↑(4*h+3 : ℕ)) (off : ∀ i j, i ≠ j → 4 ∣ A i j + 1) :
    A.det ≤ (4:ℤ)^(4*h+2) * maximum h := by
  have t := relaxed_bound hh size (liftQ_relax p diag off)
  rw [liftQ_det,bound] at t
  exact_mod_cast t

theorem sign_bound (hh : 0 < h) {X : Exact.Sq (4*h+3)} (s : Exact.Signs X) :
    X.det.natAbs^2 ≤ 4^(4*h+2) * maximum h := by
  obtain ⟨Y,y,e,n⟩ := Exact.normalise ⟨2*h+1,by omega⟩ X s
  rw [← e]
  by_cases z : Y.det = 0
  · simp [z]
  have c := Exact.candidate y n z
  have b := integral_bound hh (Fintype.card_fin _) c.pd c.diag
    (fun i j _ => by have := c.residue i j;omega)
  rw [c.square] at b
  exact_mod_cast b

end Order27.Balance
