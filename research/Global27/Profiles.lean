import Global27.Interval

/-! # Interfaces for two lists of sorted profiles

Any pair of finite lists with these completeness conditions can be
used for the terminal join. An empty first list needs no second list.
-/
namespace Global27.Spacing
open Exact Matrix

structure Faces where
  heads : List Choice
  tails : List Choice

def CompleteAt (g : Block) (q : Gate) (L : List Choice) : Prop :=
  ∀ x : Vec, Band 25 x → Sorted g 25 zero x → Top g 25 x →
    q.test (value g 25 x) = true → 0 < value g 25 x →
    front primes (setup g 25) 25 (value g 25 x) = true →
    (used g 25 = true → ¬Hot 25 x) →
      ∃ a ∈ L, Fits g 25 x (used g 25) a

structure Complete (g : Block) (v : Faces) : Prop where
  first : CompleteAt g (primary 25 (setup g 25).det) v.heads
  second : v.heads ≠ [] → CompleteAt g (secondary (setup g 25).det (peaks v.heads)) v.tails

def both (g : Block) : Faces :=
  let f := setup g 25
  let a := heads g f
  ⟨a,if a.isEmpty then [] else tails g f a⟩

variable {g : Block} {q : Gate} {x : Vec} {v : Faces} {G : Sq 27}
    {d : ℕ} {s : Set27} {i j : I} {a : Choice} {f : Fin 25 → I}

theorem nonnegative (L : List Choice) : 0 ≤ peaks L := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => exact ih.trans (le_max_right _ _)

theorem direct (h : Good g 25) (nonneg : 0 ≤ q.a) :
    CompleteAt g q
      ((Global27.scan g 25 q zero (used g 25)).filter
        (fun a => front primes (setup g 25) 25 a.val)) := by
  intro x band sorted top pass pos ok free
  obtain ⟨a,m,u⟩ := scan_complete h band sorted top pass nonneg pos free
  exact ⟨a,List.mem_filter.mpr ⟨m,by rwa [u.val]⟩,u⟩

theorem direct_both (h : Good g 25) : Complete g (both g) := by
  constructor
  · exact direct h (q:=primary 25 (setup g 25).det) zero_le_one
  intro yes
  let a := heads g (setup g 25)
  have y : a.isEmpty ≠ true := fun e => yes (List.isEmpty_iff.mp e)
  change CompleteAt _ (secondary (setup g 25).det (peaks a))
    (if a.isEmpty then [] else tails g (setup g 25) a)
  rw [ite_eq_right y]
  exact direct h (q:=secondary (setup g 25).det (peaks a)) (nonnegative a)

theorem main_profile (ok : Complete g v) (h : Place G s (mat g 25) f)
    (c : Candidate G d) (p : Sparse G)
    (gi : Greedy G s i) (gj : Greedy G s j) (ne : i ≠ j)
    (full : insert j (insert i s) = Finset.univ)
    (sorted : Sorted g 25 zero (column G f i))
    (large : cut * vol G s < vol G (insert i s)^2) :
    ∃ a ∈ v.heads, Fits g 25 (column G f i) (used g 25) a := by
  apply ok.first _ (h.band p gi.1) sorted (h.top c gi)
  · rw [Gate.test,decide_eq_true_eq,primary,h.determinant c,h.value_col c gi.1]
    simpa using large
  · rw [h.value_col c gi.1]
    exact vol_pos c.pd _
  · rw [h.value_col c gi.1]
    exact h.precheck c gi.1 gj.1 ne full primes
  exact h.free p gi.1

theorem other_profile (ok : Complete g v) (h : Place G s (mat g 25) f)
    (c : Candidate G d) (p : Sparse G)
    (gi : Greedy G s i) (gj : Greedy G s j) (ne : i ≠ j)
    (full : insert j (insert i s) = Finset.univ)
    (pair : cut * vol G s < vol G (insert i s) * vol G (insert j s))
    (mem : a ∈ v.heads) (fit : Fits g 25 (column G f i) (used g 25) a) :
    ∃ b ∈ v.tails, ∃ u : Equiv.Perm (Fin 25), Within g u ∧
      Fits g 25 (column G (f ∘ u) j) (used g 25) b ∧ b.val = vol G (insert j s) := by
  obtain ⟨u,stay,pos,sort⟩ := h.independent c j
  have bound : vol G (insert i s) ≤ peaks v.heads := by
    rw [←h.value_col c gi.1,←fit.val]
    exact peak_ge mem
  have passed : (secondary (setup g 25).det (peaks v.heads)).test
      (value g 25 (column G (f ∘ u) j)) = true := by
    rw [Gate.test,decide_eq_true_eq,secondary,h.determinant c,pos.value_col c gj.1]
    dsimp only
    rw [pow_one]
    exact pair.trans_le (mul_le_mul_of_nonneg_right bound (vol_pos c.pd _).le)
  have high := (pos.value_col c gj.1).trans_gt (vol_pos c.pd _)
  have test : front primes (setup g 25) 25 (value g 25 (column G (f ∘ u) j)) = true := by
    rw [pos.value_col c gj.1]
    exact h.precheck c gj.1 gi.1 ne.symm ((Finset.insert_comm i j s).trans full) primes
  obtain ⟨b,hit,t⟩ := ok.second (List.ne_nil_of_mem mem) _ (pos.band p gj.1) sort
    (pos.top c gj) passed high test (pos.free p gj.1)
  exact ⟨b,hit,u,stay,t,t.val.trans (pos.value_col c gj.1)⟩

end Global27.Spacing
