import Global29.ColumnPair

/-!
# Column elimination in codimension two

For every actual realization the aggregate type of each column lies in the
starting list. A cut removes a specified type by testing all its remaining
partners. Repetitions of a column type across different positions are allowed.
-/
namespace Global29.Column
open Matrix Exact Upper29
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

namespace Core.Frame

variable {a : Core} {Y : YMat}

theorem moments (h : a.Frame Y) (g : a.Good) (i j : Fin 8) :
    (∑ k, digit (a.code Y k) i * digit (a.code Y k) j) = a.moment i j := by
  have eq : a.aggregate Y * (a.aggregate Y)ᵀ = a.Fᵀ*(a.g.mat 27*a.F) := by
    rw [aggregate,transpose_mul,transpose_transpose,← h.gram]
    simp only [Matrix.mul_assoc]
  simp only [h.digit_eq g]
  change (a.aggregate Y * (a.aggregate Y)ᵀ) i j=_
  rw [eq]
  simp only [moment,Upper29.total_fin,Matrix.mul_apply,transpose_apply,F,coord,Raw.mat,Matrix.of_apply,
    ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero]

theorem sum_score (h : a.Frame Y) (g : a.Good) (ts : List (ℕ×ℕ×ℤ)) :
    (∑ k, score (fun i j => digit (a.code Y k) i * digit (a.code Y k) j) ts) =
      score a.moment ts := by
  induction ts with
  | nil => simp [score]
  | cons t ts ih =>
    obtain ⟨i,j,w⟩ := t
    simp only [score,Finset.sum_add_distrib,← Finset.mul_sum,ih]
    rw [h.moments g ⟨i%8,Nat.mod_lt _ (by decide)⟩ ⟨j%8,Nat.mod_lt _ (by decide)⟩]

theorem sum_cost (h : a.Frame Y) (g : a.Good) (w : Weight) :
    (∑ k, cost w (a.code Y k)) = a.weight w := by
  simp [cost,weight,Finset.sum_add_distrib,h.sum_score g]

theorem survives (h : a.Frame Y) (g : a.Good) {live : List ℕ} {x : ℕ} {w : Weight}
    (mem : ∀ j, a.code Y j∈live) (ok : a.kill live x w=true) (i : J) :
    a.code Y i ∈ live.erase x := by
  by_cases e : a.code Y i=x
  · subst x
    rw [kill,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    have rest : 0 ≤ ∑ j ∈ Finset.univ.erase i, cost w (a.code Y j) := by
      apply Finset.sum_nonneg
      intro j hj
      have test := List.all_eq_true.mp ok.2 _ (mem j)
      rw [Bool.or_eq_true] at test
      exact of_decide_eq_true (test.resolve_left (h.compatible g
        (Finset.mem_erase.mp hj).1.symm ok.1.1))
    have all := h.sum_cost g w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at all
    exact False.elim (ok.1.2.not_ge (by rw [← all];exact le_add_of_nonneg_right rest))
  exact (List.mem_erase_of_ne e).mpr (mem i)

theorem removed (h : a.Frame Y) (g : a.Good) {live : List ℕ} {xs : List (ℕ×Weight)}
    (mem : ∀ j, a.code Y j∈live) (ok : a.prune live xs=true) :
    ∀ j, a.code Y j ∈ dropList live xs := by
  induction xs generalizing live with
  | nil => exact mem
  | cons t xs ih =>
    obtain ⟨x,w⟩ := t
    rw [prune,Bool.and_eq_true] at ok
    rw [dropList]
    exact ih (h.survives g mem ok.1) ok.2

theorem impossible (h : a.Frame Y) (g : a.Good) {xs : List (ℕ×Weight)} {w : Weight}
    (ok : a.prune a.start xs=true) (endgame : a.finish (dropList a.start xs) w=true) :
    False := by
  have active := h.removed g (h.selected g) ok
  rw [finish,Bool.and_eq_true,decide_eq_true_eq] at endgame
  apply endgame.1.not_ge
  rw [← h.sum_cost g]
  exact Finset.sum_nonneg fun j _ => of_decide_eq_true
    (List.all_eq_true.mp endgame.2 _ (active j))

end Core.Frame

theorem exclude {a : Core} {xs : List (ℕ×Weight)} {w : Weight} {X : Sq 29}
    {p : Fin 27 → Fin 29} (legal : a.legal=true) (ok : a.prune a.start xs=true)
    (endgame : a.finish (Core.dropList a.start xs) w=true)
    (sign : Signs X) (gram_eq : ∀ i j, gram X (p i) (p j) = a.g.mat 27 i j) : False := by
  let Y : YMat := Matrix.of fun i j => X (p i) j
  have binary : Binary Y := fun i j => sign _ _
  have eq : Y*Yᵀ=a.g.mat 27 := by
    ext i j
    exact gram_eq i j
  exact (Core.orient binary eq).impossible (Core.good legal) ok endgame

#check exclude
#print axioms exclude
end Global29.Column
