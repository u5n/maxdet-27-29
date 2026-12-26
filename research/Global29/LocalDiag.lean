import Global29.LocalBits
import Global27.Certificate
import Order27.Integral
import Upper29.Algebra

/-!
# Reading local diagonal marks from a verified elimination page

Only the weights in Page.Valid are used. In particular no hypothesis
on any stored pivot beyond Page.Valid is silently added.
-/
namespace Global29
open Global27 Matrix Exact Upper29
open Order27 (liftQ)

variable {p : Page} {g : Raw} {r : ℕ} {T : ℤ}

private theorem marks_list (C : Witt) (W : ℕ) (l : List Line) (hl : l.length=r) :
    sumMarks C W l = ∑ i : Fin r,
      C.eval (W/((l[i.val]?).getD ⟨0,0,0,0,false⟩).cost.toNat) := by
  subst r
  induction l with
  | nil => simp [sumMarks]
  | cons x xs ih =>
    simp only [List.length_cons,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    rw [← ih]
    simp [sumMarks]

theorem marks_page (C : Witt) (h : p.Valid g r T) :
    sumMarks C p.W.toNat p.lines =
      ∑ i : Fin r, C.eval (p.W.toNat/(p.cost r i).toNat) :=
  marks_list C _ _ h.rows

def diagEntry (p : Page) (i : Fin r) := p.W.toNat / (p.cost r i).toNat

theorem entries (h : p.Valid g r T) (sy : (g.mat r)ᵀ=g.mat r) :
    (∀ i : Fin r, 0 < diagEntry p i) ∧
    p.L r * g.mat r * (p.L r)ᵀ = diagonal (fun i => (diagEntry p i:ℤ)) := by
  let M := p.L r * g.mat r * (p.L r)ᵀ
  have base := diagonalise sy (p.lower r) h.upper _ _ h.diag
  have prod (i j : Fin r) :
      M i j * p.cost r j = if i=j then p.W else 0 := by
    have t := congrArg (fun q : Sq r => q i j) base
    change (M * diagonal (p.cost r)) i j = (p.W • (1 : Sq r)) i j at t
    rw [mul_diagonal,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at t
    simpa only [mul_ite,mul_one,mul_zero] using t
  have value (i : Fin r) : M i i = (diagEntry p i : ℤ) ∧ 0 < diagEntry p i := by
    have a : M i i * p.cost r i = p.W := by simpa using prod i i
    have b : 0 < M i i := pos_of_mul_pos_left (a.symm ▸ h.positive) (h.costs i).le
    have ar : (M i i).toNat * (p.cost r i).toNat = p.W.toNat := by
      rw [← a,Int.toNat_mul b.le (h.costs i).le]
    unfold diagEntry
    rw [← ar,Nat.mul_div_cancel _ (show 0 < (p.cost r i).toNat by have := h.costs i;omega),Int.toNat_of_nonneg b.le]
    exact ⟨rfl,by omega⟩
  refine ⟨fun i => (value i).2,?_⟩
  ext i j
  by_cases e : i=j
  · subst j
    rw [diagonal_apply_eq]
    exact (value i).1
  rw [diagonal_apply_ne _ e]
  have m := prod i j
  rw [ite_eq_right e] at m
  exact (mul_eq_zero.mp m).resolve_right (h.costs j).ne'

theorem lift_prod {ι : Type} [Fintype ι] (A B : Matrix ι ι ℤ) :
    liftQ (A*B) = liftQ A * liftQ B := by
  ext i j
  simp only [Order27.liftQ_apply,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]

theorem diagonal_certificate (C : Witt) (h : p.Valid g r T) (sy : (g.mat r)ᵀ=g.mat r) :
    C.Certificate (liftQ (g.mat r)) (sumMarks C p.W.toNat p.lines) := by
  obtain ⟨pos,diag⟩ := entries h sy
  refine ⟨liftQ (p.L r),fun i => (diagEntry p i:ℚ),fun i => by change (0:ℚ) < (diagEntry p i:ℚ);exact_mod_cast (pos i),?_,?_⟩
  · change liftQ (p.L r) * liftQ (g.mat r) * liftQ (p.L r)ᵀ = _
    rw [← lift_prod,← lift_prod,diag]
    ext i j
    simp [Matrix.diagonal_apply]
  rw [marks_page C h]
  apply Finset.sum_congr rfl
  intro i _
  change C.mark (diagEntry p i:ℚ) = C.eval (diagEntry p i)
  rw [C.mark_repr (pos i) (by decide : 0 < 1) (by simp),mul_one]

#print axioms diagonal_certificate
end Global29
