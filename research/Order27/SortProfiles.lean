import Order27.PermuteBlocks

/-! # Sorting within equal-sized blocks by adjacent exchanges

Each adjacent inversion gives a strict decrease in a natural-valued
potential. Earlier blocks remain untouched when an exchange is made
farther along the list.
-/
namespace Order27.Four
open Extensions (head tail)

def disorder : List Box → ℕ
  | [] => 0
  | d::D => d.rank * D.length + disorder D

theorem exchange_lt {a b : Box} (h : b.rank < a.rank) (D : List Box) :
    disorder (b::a::D) < disorder (a::b::D) := by
  simp only [disorder,List.length_cons]
  linarith only [h]

theorem digits_length (L : List ℕ) (x : Fin L.sum → ℚ) :
    (digits L x).length = L.length := by
  induction L with
  | nil => rfl
  | cons r L ih => rw [digits,List.length_cons,List.length_cons,ih]

theorem improve (L : List ℕ) (x : Fin L.sum → ℚ)
    (bad : ¬ Sorted 0 0 L (digits L x)) :
    ∃ y, Same L x y ∧ disorder (digits L y) < disorder (digits L x) := by
  induction L with
  | nil => exact (bad (by simp [Sorted])).elim
  | cons r L ih =>
    have rest : ¬ Sorted r (box (head r L x)).rank L (digits L (tail r L x)) :=
      fun h => bad (by rw [digits,Sorted]; exact ⟨fun _ => Nat.zero_le _,h⟩)
    by_cases hs : Sorted 0 0 L (digits L (tail r L x))
    · cases L with
      | nil => exact (rest (by simp [Sorted])).elim
      | cons s L =>
        rw [digits,Sorted] at rest hs
        have fail := mt (fun h => And.intro h hs.2) rest
        have e : r = s := by
          by_contra ne
          exact fail (fun t => (ne t).elim)
        subst s
        have lt := lt_of_not_ge (fun h => fail (fun _ => h))
        refine ⟨_,swap_same x,?_⟩
        rw [swap_digits,digits,digits]
        exact exchange_lt lt _
    · obtain ⟨z,e,less⟩ := ih (tail r L x) hs
      let y := paste r L (head r L x) z
      have same : Same (r::L) x y := by
        apply Same.cons (Equiv.refl _)
        · rw [show head r L y = _ from head_paste _ _]
          rfl
        · rw [show tail r L y = _ from tail_paste _ _]
          exact e
      refine ⟨y,same,?_⟩
      simp only [y,digits,head_paste,tail_paste,disorder,digits_length]
      exact Nat.add_lt_add_left less _

theorem choose_sorted (L : List ℕ) (x : Fin L.sum → ℚ) :
    ∃ y, Same L x y ∧ Sorted 0 0 L (digits L y) := by
  generalize size : disorder (digits L x) = k
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases good : Sorted 0 0 L (digits L x)
    · exact ⟨x,Same.refl x,good⟩
    obtain ⟨z,h,l⟩ := improve L x good
    obtain ⟨y,t,s⟩ := ih _ (l.trans_eq size) z rfl
    exact ⟨y,h.trans t,s⟩

end Order27.Four
