import Order27.BalanceWeight

/-! # Two competing changes to a pair of parts

For an unequal pair at distance at least two, a maximizer would need
to be indifferent between merging and transferring one unit. -/
namespace Order27.Balance
variable {h a b : ℕ} {L : List ℕ}

theorem Top.compare (p : Top h (a::b::L)) (hh : 0 < h)
    (u v : ℕ) (s : u + v = a + b) :
    ((h:ℚ)+u)*(h+v)*(2-total h L) ≤ ((h:ℚ)+a)*(h+b)*(2-total h L) := by
  have q := p (u::v::L) (by simp only [List.sum_cons];omega)
  rw [pair_formula hh,pair_formula hh] at q
  have c := le_of_mul_le_mul_left q (div_pos (volume_pos hh L) (by positivity))
  have t : (u:ℚ)+v = (a:ℚ)+b := by exact_mod_cast s
  linarith only [c,congrArg ((h:ℚ) * ·) t]

theorem Top.merge_test (p : Top h (a::b::L)) (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    total h L ≤ 2 := by
  have q := p.compare hh (a+b) 0 (by omega)
  push_cast at q
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < a*b by positivity)
  linarith only [q]

theorem Top.transfer_test (p : Top h (a::b::L)) (hh : 0 < h) (ab : b+2 ≤ a) :
    2 ≤ total h L := by
  have q := p.compare hh (a-1) (b+1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ a)] at q
  push_cast at q
  have h' : (b:ℚ)+2 ≤ a := by exact_mod_cast ab
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (a:ℚ)-b-1 by linarith only [h'])
  linarith only [q]

theorem Top.merge_tie (p : Top h (a::b::L)) (hh : 0 < h) (tie : total h L = 2) :
    Top h ((a+b)::L) := by
  have v : index h (a::b::L) = index h ((a+b)::L) := by
    rw [← index_zero hh ((a+b)::L),pair_formula hh,pair_formula hh,tie]
    push_cast
    ring
  intro M s
  rw [← v]
  exact p _ (by simp only [List.sum_cons] at s ⊢;omega)

end Order27.Balance
