import Global27.Result

/-! # Global completeness of the order-27 generator

Every normalized sign matrix at or above the record has a simultaneous
permutation of its row Gram in the explicitly computed list. This theorem
does not assume that an existing external list is exhaustive.
-/
namespace Global27
open Matrix Exact

variable {d k : ℕ} {G X : Sq 27} {s : Set27} {i j : I}

def Covers (L : List Block) (G : Sq 27) : Prop :=
  ∃ g ∈ L, ∃ e : Equiv.Perm I, G.submatrix e e = mat g 27

theorem from_pair (c : Candidate G d) (p : Sparse G) (high : cut < G.det)
    (rep : Represented G s 25)
    (ne : i ≠ j) (full : insert j (insert i s) = Finset.univ)
    (gi : Greedy G s i) (gj : Greedy G s j)
    (pair : cut * vol G s < vol G (insert i s) * vol G (insert j s))
    (large : cut * vol G s < vol G (insert i s) ^ 2) :
    Covers leaves G := by
  obtain ⟨g,mg,f,pf⟩ := rep
  obtain ⟨w,pos,sort,hold⟩ := pf.sorted c i j
  obtain ⟨a,ma,first⟩ := pos.pick c p gi sort (by simpa using large)
  obtain ⟨b,mb,next⟩ := pos.after c p gi gj ne hold pair first
  obtain ⟨⟨v,both⟩,eq⟩ := pos.last_two c gi.1 gj.1 ne full first next
  have mt := pos.mutual p gi.1 gj.1 ne first next
  have test : possible (result g 25 a b (G i j)) = true := eq.symm ▸ possible_true c high
  obtain ⟨u,tidied⟩ := both.tidy
  refine ⟨tidy (finish g 25 a b (G i j)) 27,?_,tidied.full⟩
  rw [leaves,mem_distinct,List.mem_flatMap]
  refine ⟨g,mg,List.mem_flatMap.mpr ⟨a,ma,List.mem_flatMap.mpr
    ⟨b,mb,List.mem_filterMap.mpr ⟨G i j,mt,?_⟩⟩⟩⟩
  rw [ite_eq_left test]

theorem generate (c : Candidate G d) (p : Sparse G) (high : cut < G.det) :
    Covers leaves G := by
  obtain ⟨s,i,j,t⟩ := Exact.coverage (by decide) c.pd c.sym high
  have rep : Represented G s 25 := by
    have sz : s.card = 25 := by have := t.size; omega
    rw [←sz]
    exact route c p t.route
  have large := t.large
  rcases le_total (vol G (insert j s)) (vol G (insert i s)) with hi|hj
  · rw [max_eq_left hi] at large
    exact from_pair c p high rep t.different ((Finset.insert_comm j i s).trans t.complete)
      t.left t.right t.pair large
  rw [max_eq_right hj] at large
  have pair := t.pair
  rw [mul_comm (vol G (insert i s))] at pair
  exact from_pair c p high rep t.different.symm t.complete t.right t.left pair large

theorem complete (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) :
    Covers leaves G := by
  apply generate c (rare c hk)
  rw [c.square,cut]
  exact pow_lt_pow_left₀ (by push_cast;omega) (by norm_num) (by decide)

theorem normalized (signs : Signs X) (normal : Normal X)
    (record : 13293406466724593664 ≤ X.det.natAbs) :
    Covers leaves (gram X) := by
  obtain ⟨k,hk,eq⟩ := step_above signs 198087192575 (by omega)
  have c := candidate signs normal (fun e => by rw [e] at record;omega)
  rw [eq] at c
  exact complete c hk

theorem both (signs : Signs X) (normal : Normal X)
    (record : 13293406466724593664 ≤ X.det.natAbs) :
    Covers leaves (gram X) ∧ Covers leaves (gram Xᵀ) :=
  ⟨normalized signs normal record,normalized (trans_sign signs) (trans_normal normal)
    (by rw [det_transpose];exact record)⟩

end Global27
