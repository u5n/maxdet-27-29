import Closure.Rows

namespace Exact.Tree
open Matrix
variable {n d : ℕ} {G A : Sq n} {e : Equiv.Perm (Fin n)} {p : Fin n} {T : ℤ}

/-- At the end of one row, retain a maximal one-point deletion. -/
def topOK (B : Sq n) (p : Fin n) : Bool :=
  let s := front n p.val
  let x := principal B s
  (order s).all fun i => decide (principal B (insert p (s.erase i)) ≤ x)

theorem top_full (c : Candidate G d)
    (a : Agrees A G e (insert p (front n p.val)))
    (h : Greedy G ((front n p.val).map e.toEmbedding) (e p)) :
    topOK A p = true := by
  let s := front n p.val
  apply List.all_eq_true.mpr
  intro i hi
  have h₁ : i ∈ s := by simpa [order,s] using hi
  have h₂ : insert p (s.erase i) ⊆ insert p s :=
    Finset.insert_subset_insert p (Finset.erase_subset _ _)
  have h₃ := h.2 (e i) (Finset.mem_map.mpr ⟨i,h₁,rfl⟩)
  change decide (principal A (insert p (s.erase i)) ≤ principal A s) = true
  rw [decide_eq_true_eq,(a.sub h₂).calc_eq c.pd, (a.sub (Finset.subset_insert p s)).calc_eq c.pd,
    Finset.map_insert,Finset.map_erase]
  exact h₃

def next (T : ℤ) (p : Fin n) (A : Sq n) : List (Sq n) :=
  (((rows T A p p.val).filter (fun B => topOK B p)).map keep).map Stored.value

def levels (n : ℕ) (T : ℤ) : ℕ → List (Sq n)
  | 0 => [0]
  | m+1 =>
    if h : m < n then (levels n T m).flatMap (next T ⟨m,h⟩) else []

theorem route_complete (c : Candidate G d) {s : SetN n} (path : Reach G T s) :
    ∃ A ∈ levels n T s.card, ∃ e : Equiv.Perm (Fin n),
      (front n s.card).map e.toEmbedding = s ∧ Agrees A G e (front n s.card) := by
  induction path with
  | start =>
    refine ⟨0,by simp [levels],Equiv.refl _,by simp,?_⟩
    simp [Agrees]
  | grow s j _ greedy cutTest ih =>
    obtain ⟨A,mem,f,fmap,agr⟩ := ih
    have card := Finset.card_insert_of_notMem greedy.1
    have big : (insert j s).card ≤ n := by simpa using Finset.card_le_univ (insert j s)
    have lt : s.card < n := by omega
    let p : Fin n := ⟨s.card,lt⟩
    have hp : p ∉ front n s.card := by simp [p]
    obtain ⟨e,fresh,stable,img⟩ := align (e:=f) (j:=j) hp (by rw [fmap];exact greedy.1)
    have image := img.trans fmap
    have a : Agrees A G e (front n p.val) := agr.replace stable
    have b : Bound G e p T := by
      unfold Bound
      change T * vol G ((front n s.card).map e.toEmbedding) ^ (n-(s.card+1)) < _
      rw [image,fresh]; rw [card] at cutTest
      exact cutTest
    obtain ⟨B,bmem,_,ok⟩ := rows_full c a b (le_refl _)
    have g : Greedy G ((front n p.val).map e.toEmbedding) (e p) := by
      rw [fresh]
      rw [show (front n p.val).map e.toEmbedding = s from image]; exact greedy
    rw [card]
    refine ⟨B,?_,e,?_,?_⟩
    · rw [levels,dite_eq_left lt]
      apply List.mem_flatMap.mpr
      exact ⟨A,mem,List.mem_map.mpr ⟨keep B,List.mem_map.mpr
        ⟨B,List.mem_filter.mpr ⟨bmem,top_full c ok g⟩,rfl⟩,keep_eq _⟩⟩
    · change (front n (p.val+1)).map e.toEmbedding = _
      rw [front_step,Finset.map_insert,Equiv.toEmbedding_apply,fresh]
      exact congrArg (insert j) image
    · change Agrees B G e (front n (p.val+1))
      rwa [front_step]

theorem reaches_end (c : Candidate G d) (big : T < G.det) :
    ∃ e : Equiv.Perm (Fin n), G.submatrix e e ∈ levels n T n := by
  have h : Admissible G T Finset.univ := by
    intro i _
    simpa [vol_all] using big
  obtain ⟨A,ha,e,_,eq⟩ := route_complete c (path c.pd c.sym h)
  simp only [Finset.card_univ,Fintype.card_fin,front_end] at eq ha
  have he : A = G.submatrix e e := by
    ext i j
    exact eq i (Finset.mem_univ i) j (Finset.mem_univ j)
  exact ⟨e,he ▸ ha⟩

end Exact.Tree
