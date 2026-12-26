import Archive27.Five

/-!
# No simultaneous heavy row and column at five defects

Let i be the heavy row and k its companion. If j is a heavy column
and l its companion, compare the two weighted column sums against
the residual vector. The comparison forces Y i j = 1. Every negative
residual coordinate then forces a negative entry of column j, while
all trailing rows also have a negative entry. This violates the
weighted sum identity at j.
-/

namespace Archive27.Contrast.Blocks
open Matrix Finset
open Exact (Sq)

variable {Y : Sq 27} {o : Bool} {r q j k : I}

theorem Five.action (s : Five Y o r q) (a : I) (ha : a.val < 21) :
    ∑ i, residual Y r q i * Y i a =
      8 + 2*x Yᵀ a + 4*Y r a - 2*Y q a := by
  have sum (b : I) : ∑ i, singleAt b i * Y i a = Y b a := by
    simp [singleAt]
  have e (i : I) : residual Y r q i * Y i a =
      c Y i * Y i a + 4*(singleAt r i * Y i a) - 2*(singleAt q i * Y i a) := by
    unfold residual;ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,sum,
    c_action s.heavy.model,big,small,ite_eq_right (not_le.mpr ha)]
  ring

theorem Five.positive (s : Five Y o r q) (t : Five Yᵀ (!o) j k) :
    Y r j = 1 := by
  have order (i : I) : Y i j ≤ Y i k := by
    rcases s.heavy.model.signs i j with a|a
    · have e : Y i k = 1 := t.heavy.contains k t.same t.zero i a
      rw [a,e]
    rcases s.heavy.model.signs i k with b|b <;> rw [a,b]; decide
  have step (i : I) : residual Y r q i * Y i k ≤
      residual Y r q i * Y i j + 2*(small i * residual Y r q i) := by
    by_cases hi : i.val < 21
    · rw [small,ite_eq_right (not_le.mpr hi),zero_mul,mul_zero,add_zero]
      exact mul_le_mul_of_nonpos_left (order i)
        (by rcases s.nonpos i hi with a|⟨a,_⟩ <;> omega)
    have h := not_lt.mp hi
    rw [small,ite_eq_left h,one_mul,s.res_small i h]
    rcases c_tail_sign s.heavy i h with a|a <;> rw [a] <;>
      rcases s.heavy.model.signs i j with b|b <;>
      rcases s.heavy.model.signs i k with c|c <;> rw [b,c] <;> decide
  have d := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← tailSum,s.residual_tail,
    s.action k t.main,s.action j t.heavy.main,t.zero,t.heavy.low] at d
  have lim (i a : I) : Y i a = 1 ∨ Y i a = -1 := s.heavy.model.signs _ _
  have h := lim r j
  have a := lim r k
  have b := lim q j
  have c := lim q k
  omega

theorem Five.impossible (s : Five Y o r q) (t : Five Yᵀ (!o) j k) : False := by
  have u := s.positive t
  have w : Y q j = 1 := s.heavy.contains q s.same s.zero j u
  have step (i : I) : residual Y r q i * Y i j = - residual Y r q i := by
    by_cases hi : i.val < 21
    · rcases s.nonpos i hi with a|⟨a,h⟩
      · simp [a]
      rw [s.heavy.avoids i hi (s.outside i a) h j u,mul_neg_one]
    have v : Y i j = -1 := t.heavy.last_negative i (not_lt.mp hi)
    rw [v,mul_neg_one]
  have d := s.action j t.heavy.main
  rw [Finset.sum_congr rfl (fun i _ => step i),Finset.sum_neg_distrib,s.residual_sum,
    u,w,t.heavy.low] at d
  omega

theorem incompatible (m : Model Y o) (d : defects Y = 5) (a : mark Y = true)
    (b : mark Yᵀ = true) : False := by
  obtain ⟨i,h⟩ := (marked m).mp a
  obtain ⟨j,h'⟩ := (marked m.transpose).mp b
  obtain ⟨q,s⟩ := h.five d
  obtain ⟨k,t⟩ := h'.five ((defects_transpose Y).trans d)
  exact s.impossible t

#print axioms incompatible

end Archive27.Contrast.Blocks
