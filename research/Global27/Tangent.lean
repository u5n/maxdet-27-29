import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Global27.Shape

/-!
# A rational product bound for the complement of fifteen fixed indices

The factors arise from a class of size s whose binary profile on the
fixed indices has t nonzero entries. We write d = max (7 − t) 0.
No real logarithm or floating point constant is used.
-/
namespace Global27.Width
open Finset
open Hull (fibre)

variable {α β : Type}

theorem reserve (s : Finset α) (f : α → ℚ) (y : ℚ) (hy : 0 ≤ y)
    (hf : ∀ i ∈ s, 0 ≤ f i) (bound : (∑ i ∈ s, f i) + y ≤ s.card+1) :
    (∏ i ∈ s, f i) * y ≤ 1 := by
  classical
  induction s using Finset.strongInductionOn generalizing y with
  | _ s ih =>
    by_cases all : y ≤ 1 ∧ ∀ i ∈ s, f i ≤ 1
    · exact (mul_le_mul (Finset.prod_le_one₀ hf all.2) all.1 hy zero_le_one).trans_eq (one_mul _)
    have cross : ∃ i ∈ s, (f i-1)*(y-1) ≤ 0 := by
      rcases le_or_gt y 1 with small|large
      · have no : ¬ ∀ i ∈ s, f i ≤ 1 := fun h => all ⟨small,h⟩
        push Not at no
        obtain ⟨i,hi,e⟩ := no
        exact ⟨i,hi,mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)⟩
      have ex : ∃ i ∈ s, f i ≤ 1 := by
        by_contra! bad
        have z := Finset.sum_le_sum (s:=s) (f:=fun _ => (1:ℚ)) (g:=f) (fun i h => (bad i h).le)
        simp at z
        linarith
      obtain ⟨i,hi,e⟩ := ex
      exact ⟨i,hi,mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)⟩
    obtain ⟨i,hi,h⟩ := cross
    rw [←Finset.prod_erase_mul _ f hi,mul_assoc]
    apply ih (s.erase i) (Finset.erase_ssubset hi) (f i*y) (mul_nonneg (hf i hi) hy)
      (fun j hj => hf j (Finset.mem_of_mem_erase hj))
    rw [←Finset.sum_erase_add _ f hi,←Finset.card_erase_add_one hi] at bound
    push_cast at bound
    linarith only [bound,h]

def w (s d : ℕ) : ℚ := 1+s*d/42

def debt (s d : ℕ) : ℚ := (d:ℚ)^2/(42+s*d)

def ticket (s d : ℕ) : ℚ := 1+(debt s d-23/60)/(42/5)

theorem w_pos (s d : ℕ) : 0 < w s d := by unfold w;positivity

theorem ticket_pos (s d : ℕ) : 0 ≤ ticket s d := by
  have h : 0 ≤ debt s d := by unfold debt;positivity
  unfold ticket
  linarith

set_option maxHeartbeats 50000000 in
theorem table : ∀ s : Fin 13, ∀ d : Fin 8,
    w s d ≤ ((11/10)*ticket s d)^s.val := by decide +kernel

theorem compare (s d : ℕ) (hs : s ≤ 12) (hd : d ≤ 7) :
    w s d ≤ ((11/10)*ticket s d)^s :=
  table ⟨s,by omega⟩ ⟨d,by omega⟩

variable [Fintype α] [Fintype β] [DecidableEq β]

def volume (u : α → β) (d : β → ℕ) := ∏ b : β, w (fibre u b) (d b)

def bill (u : α → β) (d : β → ℕ) := ∑ i : α, debt (fibre u (u i)) (d (u i))

theorem volume_le (u : α → β) (d : β → ℕ) (size : Fintype.card α = 12) (hi : ∀ i, d i ≤ 7) :
    volume u d ≤ (11/10 : ℚ)^12 * ∏ i : α, ticket (fibre u (u i)) (d (u i)) := by
  let a := fun b => (11/10 : ℚ) * ticket (fibre u b) (d b)
  have eq : (∏ i : α, a (u i)) =
      (11/10 : ℚ)^12 * ∏ i : α, ticket (fibre u (u i)) (d (u i)) := by
    simp only [a,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,size]
  rw [←eq,←Fintype.prod_fiberwise' u a]
  apply Finset.prod_le_prod₀ (fun i _ => (w_pos _ _).le)
  intro i _
  have h : fibre u i ≤ 12 := (Fintype.card_subtype_le _).trans_eq size
  simpa only [Finset.prod_const,Finset.card_univ,a,fibre] using compare _ _ h (hi i)

theorem tangent (u : α → β) (d : β → ℕ) (size : Fintype.card α = 12) (hi : ∀ i, d i ≤ 7)
    (left : 0 ≤ 13-bill u d) :
    volume u d * (13-bill u d) ≤ (11/10 : ℚ)^12 * (42/5) := by
  let f := fun i => ticket (fibre u (u i)) (d (u i))
  have b : (∑ i : α, f i) + (13-bill u d)/(42/5) ≤ (univ : Finset α).card + 1 := by
    simp only [f,ticket,Finset.sum_add_distrib,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul,bill]
    norm_num
    linarith
  have m := reserve _ f _ (div_nonneg left (by norm_num)) (fun _ _ => ticket_pos _ _) b
  refine (mul_le_mul_of_nonneg_right (volume_le u d size hi) left).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<42/5),one_mul] at m
  exact m

end Global27.Width
