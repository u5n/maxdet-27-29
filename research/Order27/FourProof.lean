import Order27.FourSearch

/-! # Coverage of the four-letter branch-and-bound routine -/
namespace Order27.Four
open Extensions

theorem mem_addBox {r : ℕ} {x d : Box} {ds : List Box} :
    x ∈ addBox r d ds ↔ x = d ∨ x ∈ ds := by
  induction ds with
  | nil => simp [addBox]
  | cons e es ih =>
    rw [addBox]
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons,ih,or_left_comm]

theorem mem_sortBoxes {r : ℕ} {x : Box} {ds : List Box} :
    x ∈ sortBoxes r ds ↔ x ∈ ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [sortBoxes,mem_addBox,ih,List.mem_cons]

def InOrder (r : ℕ) (ds : List Box) := ds.Pairwise (fun d e => d.weight r ≤ e.weight r)

theorem order_addBox {r : ℕ} {ds : List Box} (h : InOrder r ds) (d : Box) :
    InOrder r (addBox r d ds) := by
  induction ds with
  | nil => simp [InOrder,addBox]
  | cons e es ih =>
    rw [InOrder,List.pairwise_cons] at h
    rw [InOrder,addBox]
    split
    next ok =>
      have le := of_decide_eq_true ok
      rw [List.pairwise_cons,List.pairwise_cons]
      refine ⟨?_,h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact le
      · exact le.trans (h.1 y mem)
    next bad =>
      rw [List.pairwise_cons]
      refine ⟨?_,ih h.2⟩
      intro y hy
      rcases mem_addBox.mp hy with rfl|mem
      · exact le_of_not_ge (fun e => bad (decide_eq_true e))
      · exact h.1 y mem

theorem order_sortBoxes (r : ℕ) (ds : List Box) : InOrder r (sortBoxes r ds) := by
  induction ds with
  | nil => exact List.Pairwise.nil
  | cons d ds ih => exact order_addBox ih d

theorem option_mem {r : ℕ} {d : Box} (h : d.ok r) : d ∈ options r := by
  rcases d with ⟨t,m,s⟩
  change t+m+s ≤ r at h
  rw [options,mem_sortBoxes,raw,List.mem_flatMap]
  refine ⟨s,List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  refine ⟨m,List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  exact ⟨t,List.mem_range.mpr (by omega),rfl⟩

theorem gross_anti {p w a c : ℕ} (h : a ≤ c) :
    gross p w c ≤ gross p w a := Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)

theorem rows_sound {r p w a limit : ℕ} {test : Box → ℕ → Bool}
    {ds : List Box} {d : Box} (h : rows r p w a limit test ds = true)
    (ordered : InOrder r ds) (mem : d ∈ ds) (big : limit ≤ gross p w (a + cost p r d)) :
    test d (a + cost p r d) = true := by
  induction ds with
  | nil => simp at mem
  | cons e es ih =>
    rw [InOrder,List.pairwise_cons] at ordered
    have bound : limit ≤ gross p w (a + cost p r e) := by
      apply big.trans (gross_anti (Nat.add_le_add_left _ a))
      exact Nat.mul_le_mul_left _ (List.mem_cons.mp mem |>.elim
        (fun eq => le_of_eq (congrArg (fun x => x.weight r) eq.symm)) (ordered.1 d))
    rw [rows,ite_eq_right bound.not_gt,Bool.and_eq_true] at h
    rcases List.mem_cons.mp mem with rfl|rest
    · exact h.1
    · exact ih h.2 ordered.2 rest

theorem visit_sound {p w limit r₀ k₀ a b k : ℕ} {test : List Box → Bool}
    {L : List ℕ} {D rev : List Box}
    (ok : visit p w limit test L r₀ k₀ a b rev = true) (valid : Valid L D)
    (ord : Sorted r₀ k₀ L D) (pos : 0 < p) (big : limit ≤ 96*p*k^2)
    (eq : net p w (a + energy p L D) (b + occupancy p L D) = 96*p*k^2) :
    test (rev.reverse ++ D) = true := by
  induction valid generalizing a b rev r₀ k₀ with
  | nil =>
    simp only [energy,occupancy,Nat.add_zero,List.append_nil] at eq ⊢
    rw [visit,eq,ite_eq_right big.not_gt,Nat.mul_div_cancel_left _ (by positivity)] at ok
    simp only [Nat.sqrt_eq'] at ok
    exact ok
  | @cons r d L D h _ ih =>
    rw [visit] at ok
    rw [Sorted] at ord
    have bound : limit ≤ gross p w (a + cost p r d) := by
      rw [← eq] at big
      rw [energy,← Nat.add_assoc] at big
      exact big.trans ((Nat.sub_le _ _).trans (gross_anti (Nat.le_add_right _ _)))
    have step := rows_sound ok (order_sortBoxes _ _) (option_mem h) bound
    rw [ite_eq_right (show ¬(r₀ = r ∧ d.rank < k₀) from
      fun z => z.2.not_ge (ord.1 z.1))] at step
    rw [energy,occupancy,← Nat.add_assoc,← Nat.add_assoc] at eq
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
      using ih step ord.2 eq

end Order27.Four
