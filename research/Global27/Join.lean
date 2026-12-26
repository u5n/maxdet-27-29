import Global27.Before
import Global27.Restore

/-! # Two scans per core and the admissible pairs

The first scan runs at the geometric-mean cutoff. The maximum local
survivor provides a uniform lower bound for the other scan. Candidates
which are also in the first scan can always be reused. The alternative
expression below reruns one scan, irrespective of the number of first
profiles. Both orders are permitted on a tie.
-/
namespace Global27
open Matrix Exact

def peaks (L : List Choice) := L.foldr (fun a t => max a.val t) 0

def heads (g : Block) (f : Frame) :=
  (first g 25).filter (fun a => front primes f 25 a.val)

def tails (g : Block) (f : Frame) (L : List Choice) :=
  (scan g 25 (secondary f.det (peaks L)) zero (used g 25)).filter
    (fun a => front primes f 25 a.val)

def merge (g : Block) (a b : Choice) : List Block :=
  (digits b.busy).filterMap fun t =>
    if possible (result g 25 a b t) then some (tidy (finish g 25 a b t) 27) else none

def combine (g : Block) (d : ℤ) (a b : Choice) :=
  if b.val ≤ a.val ∧ cut*d < a.val*b.val then
    (restore g 25 a b).flatMap (merge g a)
  else []

def pairs (g : Block) :=
  let f := setup g 25
  let L := heads g f
  if L.isEmpty then [] else
    let R := tails g f L
    L.flatMap fun a => R.flatMap (combine g f.det a)

variable {L : List Choice} {g : Block} {d : ℕ} {G : Sq 27} {s : Set27} {i j : I}
    {f : Fin 25 → I} {a b : Choice}

theorem peak_ge (mem : a ∈ L) : a.val ≤ peaks L := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    change _ ≤ max b.val (peaks L)
    rcases List.mem_cons.mp mem with rfl|h
    · exact le_max_left _ _
    exact (ih h).trans (le_max_right _ _)

theorem pick_tail (h : Place G s (mat g 25) f) (c : Candidate G d) (p : Sparse G)
    (gi : Greedy G s i) (gj : Greedy G s j)
    (ne : i ≠ j) (full : insert j (insert i s) = Finset.univ)
    (pair : cut * vol G s < vol G (insert i s) * vol G (insert j s))
    (mem : a ∈ L) (ok : Fits g 25 (column G f i) (used g 25) a) :
    ∃ b ∈ tails g (setup g 25) L,
      stock g 25 (column G f j) b.x ∧ b.val = vol G (insert j s) := by
  obtain ⟨v,stay,pos,sort⟩ := h.independent c j
  have bound : vol G (insert i s) ≤ peaks L := by
    rw [←h.value_col c gi.1,←ok.val]
    exact peak_ge mem
  have passed : (secondary (setup g 25).det (peaks L)).test
      (value g 25 (column G (f ∘ v) j)) = true := by
    rw [Gate.test,decide_eq_true_eq,secondary,h.determinant c,pos.value_col c gj.1]
    dsimp only
    rw [pow_one]
    exact pair.trans_le (mul_le_mul_of_nonneg_right bound (vol_pos c.pd _).le)
  have nz : 0 ≤ (secondary (setup g 25).det (peaks L)).a :=
    (vol_pos c.pd _).le.trans bound
  have positive := (pos.value_col c gj.1).trans_gt (vol_pos c.pd _)
  obtain ⟨b,hit,t⟩ := scan_complete (pos.good c) (pos.band p gj.1) sort (pos.top c gj)
    passed nz positive (pos.free p gj.1)
  have vb := t.val.trans (pos.value_col c gj.1)
  refine ⟨b,List.mem_filter.mpr ⟨hit,?_⟩,stay.stock_of (h.good c) t,vb⟩
  rw [vb]
  exact h.precheck c gj.1 gi.1 ne.symm ((Finset.insert_comm i j s).trans full) primes

theorem candidate_pair (h : Place G s (mat g 25) f) (c : Candidate G d) (p : Sparse G)
    (high : cut < G.det) (gi : Greedy G s i) (gj : Greedy G s j)
    (ne : i ≠ j) (full : insert j (insert i s) = Finset.univ)
    (pair : cut * vol G s < vol G (insert i s) * vol G (insert j s))
    (order : vol G (insert j s) ≤ vol G (insert i s))
    (left : a ∈ heads g (setup g 25)) (ok : Fits g 25 (column G f i) (used g 25) a)
    (sort : Sorted g 25 (column G f i) (column G f j)) :
    Covers (pairs g) G := by
  obtain ⟨b,right,q,vb⟩ := pick_tail h c p gi gj ne full pair left ok
  have va := ok.val.trans (h.value_col c gi.1)
  have free : a.busy = true → ¬ Hot 25 (column G f j) := by
    intro busy
    rcases ok.busyOr busy with e|e
    · exact h.free p gj.1 e
    exact h.different p gj.1 ne e
  obtain ⟨w,rest,fw⟩ := restore_complete q (h.band p gj.1) (sort.replace ok.same)
    free (vb.trans (h.value_col c gj.1).symm)
  obtain ⟨⟨u,both⟩,eq⟩ := h.last_two c gi.1 gj.1 ne full ok fw
  have hi : possible (result g 25 a w (G i j)) = true := eq.symm ▸ possible_true c high
  have digit := h.mutual p gi.1 gj.1 ne ok fw
  obtain ⟨v,done⟩ := both.tidy
  refine ⟨tidy (finish g 25 a w (G i j)) 27,?_,done.full⟩
  have non : (heads g (setup g 25)).isEmpty ≠ true := by
    intro e
    rw [List.isEmpty_iff.mp e] at left
    contradiction
  rw [pairs]
  dsimp only
  rw [ite_eq_right non]
  have eligible : b.val ≤ a.val ∧ cut*(setup g 25).det < a.val*b.val := by
    rw [vb,va,h.determinant c]
    exact ⟨order,pair⟩
  refine List.mem_flatMap.mpr ⟨a,left,List.mem_flatMap.mpr ⟨b,right,?_⟩⟩
  rw [combine,ite_eq_left eligible]
  refine List.mem_flatMap.mpr ⟨w,rest,List.mem_filterMap.mpr ⟨G i j,digit,?_⟩⟩
  rw [ite_eq_left hi]

end Global27
