import Exact.Search

/-!
# Every largest principal block is reachable

The length of the tail is arbitrary. A single-exchange local maximum is
enough. This allows different downstream pruning arguments to choose
their own block size without making any nesting assumption about maxima.
-/
namespace Upper29.Cover

open Exact Matrix

variable {n r d : ℕ} {G : Sq n} {s t : SetN n} {i j : Fin n} {T a b : ℤ}

def Maximum (G : Sq n) (s : SetN n) : Prop :=
  ∀ t : SetN n, t.card = s.card → vol G t ≤ vol G s

theorem choose (G : Sq n) (hr : r ≤ n) : ∃ s, s.card = r ∧ Maximum G s := by
  let pool := (Finset.univ : SetN n).powersetCard r
  have non : pool.Nonempty := by
    obtain ⟨t,ts,tc⟩ := Finset.exists_subset_card_eq
      (show r ≤ (Finset.univ : SetN n).card by simpa)
    exact ⟨t,Finset.mem_powersetCard.mpr ⟨ts,tc⟩⟩
  obtain ⟨u,hu,mx⟩ := Finset.exists_max_image pool (vol G) non
  have card := (Finset.mem_powersetCard.mp hu).2
  exact ⟨u,card,fun v hv => mx v (Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,hv.trans card⟩)⟩

theorem Maximum.greedy (h : Maximum G s) (fresh : j ∉ s) : Greedy G s j := by
  refine ⟨fresh,fun k hk => h _ ?_⟩
  have h' : j ∉ s.erase k := fun z => fresh (Finset.mem_of_mem_erase z)
  rw [Finset.card_insert_of_notMem h', Finset.card_erase_of_mem hk]
  have := Finset.card_pos.mpr (show s.Nonempty from ⟨k,hk⟩)
  omega

/-- Multiply rational Schur bounds along the tail using integers only. -/
theorem tail_bound (sub : s ⊆ t)
    (ha : 0 < a) (hb : 0 < b)
    (each : ∀ u, s ⊆ u → ∀ j, j ∉ u →
      b * vol G (insert j u) ≤ vol G u * a) :
    vol G t * b^(t.card-s.card) ≤ vol G s * a^(t.card-s.card) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases same : s = t
    · simp [same]
    obtain ⟨j,hj,out⟩ := Finset.exists_of_ssubset (show s ⊂ t from
      ⟨sub,fun h => same (Finset.Subset.antisymm sub h)⟩)
    have sub' : s ⊆ t.erase j := Finset.subset_erase.mpr ⟨sub,out⟩
    have step := each _ sub' j (Finset.notMem_erase _ _)
    rw [Finset.insert_erase hj] at step
    have prev := ih _ (Finset.erase_ssubset hj) sub'
    have diff : t.card - s.card = ((t.erase j).card - s.card)+1 := by
      have := Finset.card_le_card sub'
      have := Finset.card_erase_add_one hj
      omega
    rw [diff,pow_succ,pow_succ]
    calc
      _ = (b * vol G t) * b^((t.erase j).card-s.card) := by ring
      _ ≤ (vol G (t.erase j) * a) * b^((t.erase j).card-s.card) :=
        mul_le_mul_of_nonneg_right step (pow_pos hb _).le
      _ = vol G (t.erase j) * b^((t.erase j).card-s.card) * a := by ring
      _ ≤ _ := by rw [← mul_assoc (vol G s)];exact mul_le_mul_of_nonneg_right prev ha.le

theorem tail_all (ha : 0 < a) (hb : 0 < b)
    (each : ∀ u, s ⊆ u → ∀ j, j ∉ u →
      b * vol G (insert j u) ≤ vol G u * a) :
    G.det * b^(n-s.card) ≤ vol G s * a^(n-s.card) := by
  simpa only [vol_all,Finset.card_univ,Fintype.card_fin] using
    tail_bound (Finset.subset_univ s) ha hb each

theorem local_admissible (c : Candidate G d)
    (h : ∀ j, j ∉ s → Greedy G s j) (high : T < G.det) :
    Admissible G T s := by
  intro i hi
  have bp := vol_pos c.pd (s.erase i)
  have bound : G.det * vol G (s.erase i)^(n-s.card) ≤
      vol G s * vol G s^(n-s.card) := by
    refine tail_all (vol_pos c.pd s) bp ?_
    intro u su j fresh
    have outside : j ∉ s := fun z => fresh (su z)
    exact (ratio_mono c.pd c.sym (Finset.Subset.trans (Finset.erase_subset i s) su)
      fresh).trans (mul_le_mul_of_nonneg_left ((h j outside).2 i hi) (vol_pos c.pd u).le)
  rw [pow_succ']
  exact (mul_lt_mul_of_pos_right high (pow_pos bp _)).trans_le bound

theorem Maximum.reach (h : Maximum G s) (c : Candidate G d) (high : T < G.det) :
    Reach G T s :=
  path c.pd c.sym (local_admissible c (fun _ => h.greedy) high)

/-- A largest one-point extension of any proper subset passes the
    power test even when the other one-point extensions do not. -/
theorem largest_test (c : Candidate G d) (high : T < G.det)
    (jmax : ∀ i, i ∉ s → vol G (insert i s) ≤ vol G (insert j s)) :
    T * vol G s^(n-s.card) < vol G s * vol G (insert j s)^(n-s.card) := by
  refine (mul_lt_mul_of_pos_right high (pow_pos (vol_pos c.pd s) _)).trans_le
    (tail_all (vol_pos c.pd _) (vol_pos c.pd _) ?_)
  intro u su i fresh
  exact (ratio_mono c.pd c.sym su fresh).trans
    (mul_le_mul_of_nonneg_left (jmax i (fun z => fresh (su z))) (vol_pos c.pd u).le)


theorem largest_grow (c : Candidate G d) (high : T < G.det)
    (fresh : j ∉ s)
    (jmax : ∀ i, i ∉ s → vol G (insert i s) ≤ vol G (insert j s)) :
    T * vol G s^(n-(insert j s).card) < vol G (insert j s)^(n-(insert j s).card+1) := by
  have z := largest_test c high jmax
  have eq : n - s.card = n-(insert j s).card+1 := by
    have x : (insert j s).card ≤ n := by simpa using Finset.card_le_univ (insert j s)
    have := Finset.card_insert_of_notMem fresh
    omega
  rw [eq,pow_succ (vol G s),← mul_assoc,mul_comm (vol G s)] at z
  exact lt_of_mul_lt_mul_right z (vol_pos c.pd _).le

end Upper29.Cover
