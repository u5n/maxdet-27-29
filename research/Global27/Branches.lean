import Global27.Tickets

/-!
# Proofs on disjoint subsets of a level or individual subtrees

Only a path extending to a complete eligible order-25 core is relevant.
A certificate for one child pool may be reused by many incoming pages.
The roots at a given depth need not be kept in one machine-sized list.
-/
namespace Global27.Packed
open Exact Matrix
open Archive27 (Listed archive winner)

inductive Active (G : Sq 27) : Set27 → Prop
  | last {s : Set27} {i j : I} (h : Joined G cut s i j) : Active G s
  | prev {s : Set27} {j : I} (gr : Greedy G s j)
      (test : cut * vol G s ^ (27-(insert j s).card) <
        vol G (insert j s) ^ (27-(insert j s).card+1))
      (tail : Active G (insert j s)) : Active G s

variable {r k d : ℕ} {s : Set27} {G X : Sq 27} {A B : List ℕ}

theorem Active.size (a : Active G s) : s.card ≤ 25 := by
  induction a with
  | last h => have := h.size;omega
  | prev gr _ _ ih =>
    rw [Finset.card_insert_of_notMem gr.1] at ih
    omega

theorem Active.beginning (a : Active G s) (m : Reach G cut s) : Active G ∅ := by
  induction m with
  | start => exact a
  | grow _ _ _ gr t ih => exact ih (.prev gr t a)

theorem Active.atLevel (a : Active G s) (m : Reach G cut s) (lo : s.card ≤ r) (hi : r ≤ 25) :
    ∃ t, Active G t ∧ Reach G cut t ∧ t.card=r := by
  induction a with
  | last h => exact ⟨_,.last h,m,by have := h.size;omega⟩
  | prev gr t tail ih =>
    rcases lo.eq_or_lt with v|v
    · exact ⟨_,.prev gr t tail,m,v⟩
    apply ih (.grow _ _ m gr t)
    rw [Finset.card_insert_of_notMem gr.1]
    exact v

theorem active (c : Candidate G d) (high : cut < G.det) : Active G ∅ := by
  obtain ⟨s,i,j,h⟩ := Exact.coverage (by decide) c.pd c.sym high
  exact (Active.last h).beginning h.route

def Solved (r : ℕ) (A : List ℕ) : Prop :=
  ∀ {d} {G : Sq 27} {s : Set27}, Candidate G d → Sparse G → cut < G.det →
    Active G s → s.card=r → Held G s r A → Listed archive G

theorem noneSolved (r : ℕ) : Solved r [] := by
  rintro _ _ _ _ _ _ _ _ ⟨_,h,_⟩
  contradiction

theorem Solved.append (a : Solved r A) (b : Solved r B) : Solved r (A++B) := by
  rintro _ _ _ c p h m eq ⟨x,mem,z⟩
  rcases List.mem_append.mp mem with e|e
  · exact a c p h m eq ⟨x,e,z⟩
  exact b c p h m eq ⟨x,e,z⟩

theorem Solved.take (b : Solved r B) (sub : included A B=true) : Solved r A := by
  rintro _ _ _ c p h m eq ⟨x,mem,z⟩
  exact b c p h m eq ⟨x,incl sub mem,z⟩

theorem upstream (lo : r < 25) (edge : Transfer r A B) (b : Solved (r+1) B) :
    Solved r A := by
  intro d G s c p h m eq held
  cases m with
  | last t => have := t.size;omega
  | prev gr test tail =>
    have card := Finset.card_insert_of_notMem gr.1
    refine b c p h tail (card.trans (congrArg Nat.succ eq)) (edge c p gr ?_ held)
    rw [card,eq,show 27-(r+1)=26-r by omega,show 26-r+1=27-r by omega] at test
    exact test

theorem terminal (closed : Closed A) : Solved 25 A := by
  rintro d G s c p high active size ⟨x,m,f,h⟩
  cases active with
  | prev gr _ tail =>
    have q := tail.size
    rw [Finset.card_insert_of_notMem gr.1] at q
    omega
  | @last s i j t =>
    obtain ⟨q,e,done⟩ := closed x m
    rw [←e,←q.source_eq done] at h
    obtain ⟨valid,pass⟩ := Bool.and_eq_true_iff.mp done
    have ok := Ticket.complete valid (h.good c)
    have large := t.large
    apply listed_of_subset pass
    rcases le_total (vol G (insert j s)) (vol G (insert i s)) with hi|hj
    · rw [max_eq_left hi] at large
      exact Spacing.captures ok h c p high t.left t.right t.different
        ((Finset.insert_comm j i s).trans t.complete) t.pair hi large
    rw [max_eq_right hj] at large
    have pair := t.pair
    rw [mul_comm (vol G (insert i s))] at pair
    exact Spacing.captures ok h c p high t.right t.left t.different.symm t.complete pair hj large

theorem solved_listed (hi : r ≤ 25) (front : Frontier r A) (done : Solved r A)
    (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) : Listed archive G := by
  have p := rare c hk
  have h := over c hk
  obtain ⟨t,m,path,eq⟩ := (active c h).atLevel .start (by simp) hi
  exact done c p h m eq (front c p path eq)

theorem solved_optimal (hi : r ≤ 25) (front : Frontier r A) (done : Solved r A) :
    Exact.Optimal 27 13293406466724593664 :=
  Archive27.optimal_of_coverage (fun _ hk _ c => solved_listed hi front done c hk.le)

theorem solved_rigidity (hi : r ≤ 25) (front : Frontier r A) (done : Solved r A)
    (sg : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs) :
    X.det.natAbs = 13293406466724593664 ∧
    (∃ e : Equiv.Perm I, gram X = winner.submatrix e e) ∧
    (∃ e : Equiv.Perm I, gram Xᵀ = winner.submatrix e e) := by
  have row {Y : Sq 27} (sy : Signs Y) (ny : Normal Y) (b : 13293406466724593664 ≤ Y.det.natAbs) :
      Y.det.natAbs = 13293406466724593664 ∧
        ∃ e : Equiv.Perm I, gram Y = winner.submatrix e e := by
    obtain ⟨k,hk,eq⟩ := step_above sy 198087192575 (by omega)
    have c := candidate sy ny (fun e => by rw [e] at b;omega)
    rw [eq] at c
    exact Archive27.listed sy (solved_listed hi front done c hk)
  have v := row sg n big
  exact ⟨v.1,v.2,(row (trans_sign sg) (trans_normal n) (by rw [det_transpose];exact big)).2⟩

end Global27.Packed
