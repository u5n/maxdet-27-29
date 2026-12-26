import Panel25.Metrics

namespace Panel25
open Exact Matrix

private theorem extend {G : Sq 4} (p : G.PosDef) (sy : Gᵀ = G)
    {s t : SetN 4} {j : Fin 4} {u : ℤ} (sub : s ⊆ t) (hj : j ∉ t)
    (b : vol G (insert j s) ≤ u * vol G s) :
    vol G (insert j t) ≤ u * vol G t := by
  apply le_of_mul_le_mul_left _ (vol_pos p s)
  calc
    _ ≤ vol G t * vol G (insert j s) := ratio_mono p sy sub hj
    _ ≤ vol G t * (u * vol G s) := mul_le_mul_of_nonneg_left b (vol_pos p t).le
    _ = _ := by ring

private theorem last_three {G : Sq 4} (p : G.PosDef) (sy : Gᵀ = G)
    {s : SetN 4} {u : ℤ} (hu : 0 ≤ u) (sub : s ⊆ {0})
    (b : ∀ j : Fin 4, j ≠ 0 → vol G (insert j s) ≤ u * vol G s) :
    G.det ≤ u ^ 3 * G 0 0 := by
  have b1 := extend p sy sub (show 1 ∉ ({0} : SetN 4) by decide) (b 1 (by decide))
  have b2 := extend p sy (sub.trans (show ({0} : SetN 4) ⊆ {1,0} by decide))
    (show 2 ∉ ({1,0} : SetN 4) by decide) (b 2 (by decide))
  have b3 := extend p sy (sub.trans (show ({0} : SetN 4) ⊆ {2,1,0} by decide))
    (show 3 ∉ ({2,1,0} : SetN 4) by decide) (b 3 (by decide))
  rw [show insert 3 ({2,1,0} : SetN 4) = Finset.univ by decide, vol_all] at b3
  rw [vol_one] at b1
  refine (b3.trans (mul_le_mul_of_nonneg_left (b2.trans
    (mul_le_mul_of_nonneg_left b1 hu)) hu)).trans_eq ?_
  ring

variable {x y z w : V}

theorem High.first (h : High x y z w) :
    39326 < x.N ∨ 39326 < y.N ∨ 39326 < z.N ∨ 39326 < w.N := by
  by_contra! e
  obtain ⟨p,d⟩ := h.metric
  have t := last_three p (metric_symm _) (s:=∅) (u:=39326) (by decide)
    (Finset.empty_subset _) (by
      intro j hj
      rw [vol_empty, mul_one, show insert j (∅ : SetN 4) = {j} from rfl, vol_one]
      fin_cases j
      · exact False.elim (hj rfl)
      · exact e.2.1
      · exact e.2.2.1
      · exact e.2.2.2)
  exact (by decide : 39326 ^ 3 * 39326 < target).not_ge
    ((d.trans t).trans (mul_le_mul_of_nonneg_left e.1 (by decide)))

theorem High.second (h : High x y z w) (hm : (26*1484)^3 * x.N < target) :
    26*1484*x.N < area x y ∨ 26*1484*x.N < area x z ∨ 26*1484*x.N < area x w := by
  by_contra! e
  obtain ⟨p,d⟩ := h.metric
  have t := last_three p (metric_symm _) (s:={0}) (u:=26*1484) (by decide)
    (by decide) (by
      intro j hj
      rw [vol_one, show insert j ({0} : SetN 4) = {0,j} by rw [Finset.pair_comm],
        metric_two _ hj.symm]
      fin_cases j
      · exact False.elim (hj rfl)
      · exact e.1
      · exact e.2.1
      · exact e.2.2)
  exact hm.not_ge (d.trans t)

theorem High.third (h : High x y z w) :
    target * area x y ≤ mass x y z ^ 2 ∨ target * area x y ≤ mass x y w ^ 2 := by
  obtain ⟨p,d⟩ := h.metric
  have hj := jacobi p (metric_symm _) {0,1}
    (show 2 ∉ ({0,1} : SetN 4) by decide) (show 3 ∉ ({0,1} : SetN 4) by decide)
    (by decide)
  have le := mul_le_mul_of_nonneg_left d (vol_pos p {0,1}).le
  rw [show insert 2 (insert 3 ({0,1} : SetN 4)) = Finset.univ by decide,vol_all,
      show insert 2 ({0,1} : SetN 4) = {0,1,2} by decide,
      show insert 3 ({0,1} : SetN 4) = {0,1,3} by decide,
      metric_three _ (by decide) (by decide) (by decide),
      metric_three _ (by decide) (by decide) (by decide)] at hj
  have k := (le.trans_eq hj).trans (sub_le_self _ (sq_nonneg _))
  rw [metric_two _ (by decide), mul_comm _ target] at k
  change target * area x y ≤ mass x y z * mass x y w at k
  by_contra! bad
  nlinarith only [sq_nonneg (mass x y z - mass x y w),bad.1,bad.2,k]

end Panel25
