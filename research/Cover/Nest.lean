import Cover.Walk

/-!
# A common endpoint for the prefix and the two-point search

Choose a largest principal block missing two indices, then erase one
index from that block by the largest-deletion rule. Although the latter
block need not be globally largest of its size, every one-point extension
of it has volume no greater than the chosen core. In particular it meets
all the deletion bounds used by the three-profile certificates.
-/
namespace Upper29.Cover

open Exact Matrix
variable {n d : ℕ} {G : Sq n} {s : SetN n} {u i j : Fin n} {T : ℤ}

def Limited (G : Sq n) (s : SetN n) : Prop :=
  ∀ k ∈ s, ∀ x ∉ s, vol G (insert x s) * vol G (s.erase k) ≤ vol G s ^ 2

structure Nest (G : Sq n) (T : ℤ) (s : SetN n) (u i j : Fin n) : Prop where
  size : s.card + 3 = n
  path : Reach G T s
  greedy : Greedy G s u
  test : T * vol G s ^ 2 < vol G (insert u s) ^ 3
  top : Maximum G (insert u s)
  limit : Limited G s
  pair : Joined G T (insert u s) i j

theorem nested_limit (c : Candidate G d) (gr : Greedy G s u)
    (mx : Maximum G (insert u s)) : Limited G s := by
  intro k hk x hx
  have step := mx (insert x s) (by rw [Finset.card_insert_of_notMem hx,
    Finset.card_insert_of_notMem gr.1])
  exact (mul_le_mul_of_nonneg_right step (vol_pos c.pd _).le).trans
    (extend_bound c.pd c.sym gr hk)

theorem two_at (c : Candidate G d) (high : T < G.det)
    (mx : Maximum G s) (sz : s.card + 2 = n) :
    ∃ i j, Joined G T s i j := by
  obtain ⟨i,j,ne,hi,hj,full⟩ := last_two sz
  have eq := jacobi c.pd c.sym s hi hj ne
  rw [full,vol_all] at eq
  have pair : T * vol G s < vol G (insert i s) * vol G (insert j s) := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left high (vol_pos c.pd s)).trans_le
      (eq.trans_le (sub_le_self _ (sq_nonneg _)))
  refine ⟨i,j,sz,ne,full,mx.reach c high,mx.greedy hi,mx.greedy hj,
    pair,pair.trans_le ?_,eq⟩
  rw [sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (vol_pos c.pd _).le
    ((vol_pos c.pd _).le.trans (le_max_left _ _))

theorem nested (size : 3 ≤ n) (c : Candidate G d) (high : T < G.det) :
    ∃ s u i j, Nest G T s u i j := by
  obtain ⟨t,sz,top⟩ := choose_core G (by omega)
  have mx : Maximum G t := top
  obtain ⟨i,j,pair⟩ := two_at c high mx sz
  cases pair.route with
  | start => simp at sz;omega
  | grow s u old gr big =>
    have len := Finset.card_insert_of_notMem gr.1
    rw [show n - (insert u s).card = 2 by omega] at big
    exact ⟨s,u,i,j,by omega,old,gr,big,mx,nested_limit c gr mx,pair⟩

theorem Nest.absent (h : Nest G T s u i j) :
    i ∉ s ∧ j ∉ s ∧ i ≠ u ∧ j ≠ u := by
  have a := h.pair.left.1
  have b := h.pair.right.1
  simp only [Finset.mem_insert,not_or] at a b
  exact ⟨a.2,b.2,a.1,b.1⟩

theorem Nest.upper (h : Nest G T s u i j) (x : Fin n) (fresh : x ∉ s) :
    vol G (insert x s) ≤ vol G (insert u s) :=
  h.top _ (by rw [Finset.card_insert_of_notMem fresh,
    Finset.card_insert_of_notMem h.greedy.1])

theorem Nest.transfer (h : Nest G T s u i j) (c : Candidate G d) (x : Fin n)
    (fresh : x ∉ insert u s) :
    vol G s * vol G (insert x (insert u s)) ≤ vol G (insert u s)^2 := by
  have out := fun (a : x ∈ s) => fresh (Finset.mem_insert_of_mem a)
  exact (ratio_mono c.pd c.sym (Finset.subset_insert u s) fresh).trans
    (by rw [sq];exact mul_le_mul_of_nonneg_left (h.upper x out) (vol_pos c.pd _).le)

end Upper29.Cover
