import Exact.Basics

/-!
# Eliminating column types by linear inequalities

An observation map assigns one of finitely many types to each column of
a sign matrix. The total of each chosen integer score is prescribed by
the row Gram. If some anchor type consumes more than the total, a distinct
column must have negative score. Excluding all such pairs deletes the
anchor type. The pair check only needs to be a necessary condition.
-/
namespace Global29.Separation

variable {α β J : Type} [Fintype J] [DecidableEq J]

structure Rules (α β : Type) where
  possible : α → α → Bool
  cost : β → α → ℤ
  total : β → ℤ

structure Sound (r : Rules α β) (f : J → α) : Prop where
  pair : ∀ i j, i ≠ j → r.possible (f i) (f j) = true
  sum : ∀ w, ∑ j, r.cost w (f j) = r.total w

def cut (r : Rules α β) (live : List α) (n : ℕ) (w : β) : Bool :=
  let neg := live.filter (fun y => decide (r.cost w y < 0))
  (live.take n).all (fun x => decide (r.total w < r.cost w x) &&
    neg.all (fun y => !(r.possible x y)))

variable {r : Rules α β} {f : J → α} {live : List α} {n : ℕ} {w : β}

theorem remove (h : Sound r f) (inList : ∀ i, f i ∈ live)
    (ok : cut r live n w = true) (i : J) : f i ∈ live.drop n := by
  have mem := inList i
  rw [← List.take_append_drop n live,List.mem_append] at mem
  rcases mem with mem | mem
  · have ck := List.all_eq_true.mp ok _ mem
    rw [Bool.and_eq_true,decide_eq_true_eq] at ck
    have rest : 0 ≤ ∑ j ∈ Finset.univ.erase i, r.cost w (f j) := by
      apply Finset.sum_nonneg
      intro j hj
      by_contra! ng
      have bad : f j ∈ live.filter (fun y => decide (r.cost w y < 0)) := List.mem_filter.mpr ⟨inList j,decide_eq_true ng⟩
      have need := List.all_eq_true.mp ck.2 (f j) bad
      rw [h.pair _ _ (Finset.mem_erase.mp hj).1.symm] at need
      contradiction
    have entire := h.sum w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at entire
    exact False.elim ((not_le.mpr ck.1) (by rw [← entire]; exact le_add_of_nonneg_right rest))
  exact mem

def run (r : Rules α β) (live : List α) : List (ℕ × β) → Bool
  | [] => live.isEmpty
  | (n,w) :: xs => cut r live n w && run r (live.drop n) xs

theorem impossible [Nonempty J] {xs : List (ℕ × β)}
    (h : Sound r f) (inList : ∀ i, f i ∈ live)
    (ok : run r live xs = true) : False := by
  induction xs generalizing live with
  | nil =>
    obtain ⟨i⟩ : Nonempty J := inferInstance
    have ne := inList i
    cases live <;> simp_all [run]
  | cons s xs ih =>
    rw [run,Bool.and_eq_true] at ok
    exact ih (remove h inList ok.1) ok.2

end Global29.Separation
