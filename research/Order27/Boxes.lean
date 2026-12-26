import Order27.Orbit
import Order27.FourSearch

/-! # Counting the four allowed entries of a column

The three stored counts determine the fourth and hence the entire
multiset of entries. Equal counts give an actual permutation of indices.
-/
namespace Order27.Four
open Matrix
open Extensions (head tail)
variable {ι : Type} {r : ℕ} {L : List ℕ}

def Letters (x : ι → ℚ) := ∀ i, x i = -5 ∨ x i = -1 ∨ x i = 3 ∨ x i = 7

theorem Letters.comp {κ : Type} {x : ι → ℚ} (h : Letters x) (f : κ → ι) :
    Letters (x ∘ f) := fun i => h (f i)

theorem Letters.head {x : Fin (r::L).sum → ℚ} (h : Letters x) :
    Letters (head r L x) := (h.comp _).comp _

theorem Letters.tail {x : Fin (r::L).sum → ℚ} (h : Letters x) :
    Letters (tail r L x) := (h.comp _).comp _

def freq (x : Fin r → ℚ) (a : ℚ) := Fintype.card {i // x i = a}
def box (x : Fin r → ℚ) : Box := ⟨freq x 3, freq x (-5), freq x 7⟩

theorem freq_sum (x : Fin r → ℚ) (a c : ℚ) :
    (freq x a:ℚ) * c = ∑ i, if x i = a then c else 0 := by
  rw [freq,Fintype.card_subtype,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem sum_four {x : Fin r → ℚ} (h : Letters x) (f : ℚ → ℚ) :
    ∑ i, f (x i) = (freq x (-1):ℚ) * f (-1) + (box x).three * f 3 +
      (box x).minus * f (-5) + (box x).seven * f 7 := by
  simp only [box,freq_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with e|e|e|e <;> norm_num [e]

theorem total {x : Fin r → ℚ} (h : Letters x) :
    freq x (-1) + (box x).three + (box x).minus + (box x).seven = r := by
  have s := sum_four h (fun _ => 1)
  simp only [mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  exact_mod_cast s.symm

theorem box_valid {x : Fin r → ℚ} (h : Letters x) : (box x).ok r := by
  have s := total h
  unfold Box.ok
  omega

theorem outside_zero {x : Fin r → ℚ} (h : Letters x) {a : ℚ}
    (m : a ≠ -5) (n : a ≠ -1) (t : a ≠ 3) (s : a ≠ 7) : freq x a = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun i => ?_⟩
  have hi := h i
  rw [i.property] at hi
  exact hi.elim m (fun e => e.elim n (fun f => f.elim t s))

theorem same_box {x y : Fin r → ℚ} (hx : Letters x) (hy : Letters y)
    (eq : box x = box y) (a : ℚ) : freq x a = freq y a := by
  by_cases m : a = -5
  · subst a
    exact congrArg Box.minus eq
  by_cases n : a = -1
  · subst a
    have s := total hx
    rw [eq] at s
    have t := total hy
    omega
  by_cases t : a = 3
  · subst a
    exact congrArg Box.three eq
  by_cases s : a = 7
  · subst a
    exact congrArg Box.seven eq
  rw [outside_zero hx m n t s,outside_zero hy m n t s]

theorem same_permutation {x y : Fin r → ℚ} (hx : Letters x) (hy : Letters y)
    (eq : box x = box y) : ∃ e : Equiv.Perm (Fin r), x ∘ e = y := by
  let f (a : ℚ) : {i // y i = a} ≃ {i // x i = a} :=
    Fintype.equivOfCardEq (same_box hx hy eq a).symm
  let e := (Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv x))
  refine ⟨e,?_⟩
  funext i
  exact (f (y i) ⟨i,rfl⟩).property

def digits : (L : List ℕ) → (Fin L.sum → ℚ) → List Box
  | [], _ => []
  | r::L, x => box (head r L x) :: digits L (tail r L x)

theorem digits_valid {x : Fin L.sum → ℚ} (h : Letters x) : Valid L (digits L x) := by
  induction L with
  | nil => exact .nil
  | cons r L ih => exact .cons (box_valid h.head) (ih h.tail)

end Order27.Four
