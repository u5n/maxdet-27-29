import Global27.Limits
import Global27.Order
import Global27.Sort

/-! # Coverage of all reachable intermediate orders -/
namespace Global27
open Matrix Exact

variable {r d : ℕ} {G : Sq 27} {s : Set27} {g : Block} {f : Fin r → I} {i j : I}

theorem Place.determinant (h : Place G s (mat g r) f) (c : Candidate G d) :
    (setup g r).det = vol G s := (setup_valid (h.good c)).det.trans h.det.symm

theorem Place.pick (h : Place G s (mat g r) f) (c : Candidate G d) (p : Sparse G)
    (gr : Greedy G s j) (sorted : Sorted g r zero (column G f j))
    (test : cut * vol G s ^ (26-r) < vol G (insert j s) ^ (27-r)) :
    ∃ a ∈ first g r, Fits g r (column G f j) (used g r) a := by
  apply scan_complete (h.good c) (h.band p gr.1) sorted (h.top c gr)
  · rw [Gate.test,decide_eq_true_eq,primary,h.determinant c,h.value_col c gr.1]
    simpa only [one_mul] using test
  · exact zero_le_one
  · rw [h.value_col c gr.1]
    exact vol_pos c.pd _
  exact h.free p gr.1

theorem Place.after (h : Place G s (mat g r) f) (c : Candidate G d) (p : Sparse G)
    (gi : Greedy G s i) (gj : Greedy G s j) (ne : i ≠ j)
    (sort : Sorted g r (column G f i) (column G f j))
    (test : cut * vol G s < vol G (insert i s) * vol G (insert j s))
    {a : Choice} (ok : Fits g r (column G f i) (used g r) a) :
    ∃ b ∈ second g r a, Fits g r (column G f j) a.busy b := by
  have v : a.val = vol G (insert i s) := ok.val.trans (h.value_col c gi.1)
  apply scan_complete (h.good c) (h.band p gj.1) (sort.replace ok.same) (h.top c gj)
  · rw [Gate.test,decide_eq_true_eq,secondary,h.determinant c,h.value_col c gj.1,v]
    simpa only [pow_one] using test
  · exact v.symm ▸ (vol_pos c.pd _).le
  · rw [h.value_col c gj.1]
    exact vol_pos c.pd _
  intro busy
  rcases ok.busyOr busy with hit|hit
  · exact h.free p gj.1 hit
  exact h.different p gj.1 ne hit

theorem Place.child (h : Place G s (mat g r) f) (c : Candidate G d) (p : Sparse G)
    (gr : Greedy G s j)
    (test : cut * vol G s ^ (26-r) < vol G (insert j s) ^ (27-r)) :
    ∃ g' ∈ children g r, ∃ w, Place G (insert j s) (mat g' (r+1)) w := by
  obtain ⟨w,pw,sw,_⟩ := h.sorted c j j
  obtain ⟨a,inList,ok⟩ := pw.pick c p gr sw test
  exact ⟨_,List.mem_map.mpr ⟨a,inList,rfl⟩,(pw.extend c gr.1 ok.col).tidy⟩

def Represented (G : Sq 27) (s : Set27) (r : ℕ) : Prop :=
  ∃ g ∈ layer r, ∃ f, Place G s (mat g r) f

theorem route (c : Candidate G d) (p : Sparse G) (h : Reach G cut s) :
    Represented G s s.card := by
  induction h with
  | start =>
    rw [Finset.card_empty]
    exact ⟨[],List.mem_singleton_self _,Fin.elim0,fun i => Fin.elim0 i,by simp,
      fun i => Fin.elim0 i⟩
  | grow s j prev gr test ih =>
    have card : s.card < 27 := by
      have le := Finset.card_le_univ (insert j s)
      rw [Finset.card_insert_of_notMem gr.1,Fintype.card_fin] at le
      exact le
    rw [Finset.card_insert_of_notMem gr.1] at test ⊢
    rw [show 27-(s.card+1) = 26-s.card by omega,
      show 26-s.card+1 = 27-s.card by omega] at test
    obtain ⟨g,mem,f,pos⟩ := ih
    obtain ⟨b,hit,out⟩ := pos.child c p gr test
    exact ⟨b,mem_distinct.mpr (List.mem_flatMap.mpr ⟨g,mem,hit⟩),out⟩

end Global27
