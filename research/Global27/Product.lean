import Global27.Cells

/-! # Multiplication of the conditional bounds by deleting one coordinate -/
namespace Global27.Width
open Matrix Order27 Hull Finset
variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    {u : α → β} {d : β → ℕ} {H : Mat α}

def omitAt (u : α → β) (i : α) : Drop i → β := u ∘ Subtype.val

theorem fibre_step (u : α → β) (i : α) (b : β) :
    fibre u b = fibre (omitAt u i) b + if u i=b then 1 else 0 := by
  let v := fun j => if u j=b then (1:ℚ) else 0
  have h : ∑ j, v j = (∑ x : Drop i, v x) + v i := by
    rw [←Equiv.sum_comp (oneEquiv i) v,Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    rfl
  change (∑ j, if u j=b then (1:ℚ) else 0) =
    (∑ x, if omitAt u i x=b then (1:ℚ) else 0) + (if u i=b then 1 else 0) at h
  rw [class_sum,class_sum,mul_one,mul_one] at h
  by_cases m : u i=b <;> simp only [m,ite_true,ite_false] at h ⊢ <;> exact_mod_cast h

theorem unit_rate (s t : ℕ) :
    24 + base t - s*base t^2/(24+s*base t) = 24*w (s+1) t/w s t := by
  have h := w_pos s t
  have j : 24+s*base t = 24*w s t := by unfold base w;ring
  rw [j]
  field_simp
  unfold base w
  push_cast
  ring

theorem Cells.next (c : Cells H u d) (i : α) :
    H.det ≤ (front H i).det *
      (24*w (fibre (omitAt u i) (u i)+1) (d (u i))/w (fibre (omitAt u i) (u i)) (d (u i))) := by
  rw [det_one c.pd,←unit_rate]
  have p := c.restrict i
  apply mul_le_mul_of_nonneg_left _ p.pd.det_pos.le
  have first := c.same i i rfl
  rw [atDiag,ite_eq_left rfl] at first
  apply sub_le_sub first
  rcases Nat.eq_zero_or_pos (d (u i)) with z|pos
  · rw [z,show base 0=0 by norm_num [base]]
    simpa using q_nn p.pd (tailCol H i)
  apply p.face_test
  intro j hj
  have h : u j=u i := hj
  rw [tailCol,c.full j i h (h.symm ▸ pos),atDiag,ite_eq_right j.property,zero_add,h]

variable [Fintype β]

theorem volume_step (u : α → β) (d : β → ℕ) (i : α) :
    volume u d = volume (omitAt u i) d *
      (w (fibre (omitAt u i) (u i)+1) (d (u i))/w (fibre (omitAt u i) (u i)) (d (u i))) := by
  rw [volume,volume,←Finset.prod_erase_mul _ _ (mem_univ (u i)),
    ←Finset.prod_erase_mul _ (fun b => w (fibre (omitAt u i) b) (d b)) (mem_univ (u i))]
  have same : (∏ b ∈ univ.erase (u i), w (fibre u b) (d b)) =
      ∏ b ∈ univ.erase (u i), w (fibre (omitAt u i) b) (d b) := by
    refine Finset.prod_congr rfl ?_
    intro b hb
    rw [fibre_step u i b,ite_eq_right (Finset.mem_erase.mp hb).1.symm,Nat.add_zero]
  rw [same,fibre_step u i (u i),ite_eq_left rfl]
  have h := w_pos (fibre (omitAt u i) (u i)) (d (u i))
  field_simp

theorem Cells.product (c : Cells H u d) :
    H.det ≤ 24^Fintype.card α * volume u d := by
  generalize e : Fintype.card α = n
  induction n using Nat.strong_induction_on generalizing α with
  | _ n ih =>
    rcases isEmpty_or_nonempty α with empty|ne
    · simp [←e,volume,fibre,w]
    obtain ⟨i⟩ := ne
    have count := drop_card i
    rw [e] at count
    have l := ih (Fintype.card (Drop i)) (by omega) (c.restrict i) rfl
    refine (c.next i).trans ?_
    refine (mul_le_mul_of_nonneg_right l ?_).trans_eq ?_
    · have := w_pos (fibre (omitAt u i) (u i)+1) (d (u i))
      have := w_pos (fibre (omitAt u i) (u i)) (d (u i))
      positivity
    rw [←count,pow_succ,volume_step u d i]
    change (24:ℚ)^_ * volume (omitAt u i) d * _ = _
    ring

end Global27.Width
