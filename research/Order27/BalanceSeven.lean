import Order27.BalanceRigid

/-! # At most seven parts at a full-order maximum -/
namespace Order27.Balance
variable {h a b : ℕ} {L : List ℕ}

theorem smallest (ne : L ≠ []) :
    ∃ a R, L.Perm (a::R) ∧ ∀ x ∈ R, a ≤ x := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L ne
  obtain ⟨a,ha,le⟩ := L.toFinset.exists_min_image id ⟨x,List.mem_toFinset.mpr hx⟩
  have e := List.perm_cons_erase (List.mem_toFinset.mp ha)
  exact ⟨a,_,e,fun y hy => le y (List.mem_toFinset.mpr (e.mem_iff.mpr (.tail _ hy)))⟩

theorem sum_lower (lb : ∀ x ∈ L, b ≤ x) : L.length*b ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.length_cons,Nat.succ_mul,List.sum_cons,Nat.add_comm x]
    exact Nat.add_le_add (ih (fun y h => lb y (.tail _ h))) (lb x (.head _))

theorem sum_upper (hh : 0 < h) (ub : ∀ x ∈ L, x ≤ a) :
    (L.sum:ℚ) ≤ ((h:ℚ)+a)*total h L := by
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    rw [List.sum_cons,Nat.cast_add,total_cons,mul_add]
    refine add_le_add ?_ (ih (fun y h => ub y (.tail _ h)))
    have u : (h:ℚ) + x ≤ (h:ℚ) + a :=
      add_le_add_right (by exact_mod_cast ub x (.head _)) _
    unfold load
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (x:ℚ)]
    exact mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)

theorem Top.seven (p : Top h L) (hh : 0 < h) (pos : Positive L)
    (size : L.sum = 4*h+3) : L.length ≤ 7 := by
  by_contra! large
  obtain ⟨a,S,e,lo⟩ := smallest (L:=L) (by rintro rfl; simp at large)
  have many := e.length_eq
  rw [List.length_cons] at many
  obtain ⟨b,R,f,lb⟩ := smallest (L:=S) (by rintro rfl; simp at many;omega)
  have len := f.length_eq
  rw [List.length_cons] at len
  have ab := lo b (f.mem_iff.mpr (.head _))
  have six : 6*b ≤ R.sum :=
    (Nat.mul_le_mul_right _ (show 6 ≤ R.length by omega)).trans (sum_lower lb)
  have v := e.trans (f.cons a)
  have t := p.perm v
  have s := v.sum_eq.symm.trans size
  have q := pos.perm v
  have upper := t.merge_test hh q.head q.tail.head
  have bal := t.balanced hh q s
  have cap : (R.sum:ℚ) ≤ ((h:ℚ)+(a+1 : ℕ))*2 := by
    refine (sum_upper (L:=R) hh (fun x hx =>
      bal x (.tail _ (.tail _ hx)) a (.head _))).trans ?_
    exact mul_le_mul_of_nonneg_left upper (by positivity)
  have cmp : R.sum ≤ (h+(a+1))*2 := by exact_mod_cast cap
  simp only [List.sum_cons] at s
  omega

end Order27.Balance
