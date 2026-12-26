import Global27.Sieve
import Global27.Resume

/-!
# Substitutable terminal plans for the global bound

Every plan checked on every represented order-25 block suffices.
In particular the closed plan using the original scans now rejects
invalid cross-term intervals before any combinatorial restoration.
-/
namespace Global27.Spacing
open Exact Matrix
open Archive27 (Listed archive winner)
open Packed (Frontier resume finishFrom)

variable {g : Block} {G X : Sq 27} {k d : ℕ} {L : List Block}
    {r : ℕ} {A : List ℕ} {V : Block → Faces}

def check (V : Block → Faces) (L : List Block) :=
  let pool := Std.TreeSet.ofList targets
  L.all (fun g => (run g (V g)).all (accepts pool))

def ValidOn (V : Block → Faces) (L : List Block) : Prop :=
  ∀ g ∈ L, Good g 25 → Complete g (V g)

theorem check_split (V : Block → Faces) (a b : List Block) :
    check V (a++b) = (check V a && check V b) := List.all_append

theorem gather (root : Roots 25 L) (valid : ValidOn V L) (c : Candidate G d)
    (p : Sparse G) (high : cut < G.det) : ∃ g ∈ L, Covers (run g (V g)) G := by
  obtain ⟨s,i,j,t⟩ := Exact.coverage (by decide) c.pd c.sym high
  obtain ⟨g,m,f,h⟩ := root c p t.route (by have := t.size;omega)
  refine ⟨g,m,?_⟩
  have ok := valid g m (h.good c)
  have large := t.large
  rcases le_total (vol G (insert j s)) (vol G (insert i s)) with hi|hj
  · rw [max_eq_left hi] at large
    exact captures ok h c p high t.left t.right t.different
      ((Finset.insert_comm j i s).trans t.complete) t.pair hi large
  rw [max_eq_right hj] at large
  have pair := t.pair
  rw [mul_comm (vol G (insert i s))] at pair
  exact captures ok h c p high t.right t.left t.different.symm t.complete pair hj large

theorem listed (root : Roots 25 L) (valid : ValidOn V L) (ok : check V L = true)
    (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) : Listed archive G := by
  obtain ⟨g,m,h⟩ := gather root valid c (rare c hk) (over c hk)
  exact listed_of_subset (List.all_eq_true.mp ok g m) h

theorem valid_both (L : List Block) : ValidOn both L :=
  fun _ _ h => direct_both h

def closeFrom (r : ℕ) (A : List ℕ) := check both (finishFrom r A)

theorem optimal (hr : r ≤ 25) (f : Frontier r A) (ok : closeFrom r A = true) :
    Exact.Optimal 27 13293406466724593664 :=
  Archive27.optimal_of_coverage (fun _ hk _ c =>
    listed (resume hr f) (valid_both _) ok c hk.le)

theorem rigidity (hr : r ≤ 25) (f : Frontier r A) (ok : closeFrom r A = true)
    (s : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs) :
    X.det.natAbs = 13293406466724593664 ∧
    (∃ e : Equiv.Perm I, gram X = winner.submatrix e e) ∧
    (∃ e : Equiv.Perm I, gram Xᵀ = winner.submatrix e e) := by
  have row {Y : Sq 27} (sy : Signs Y) (ny : Normal Y) (b : 13293406466724593664 ≤ Y.det.natAbs) :
      Y.det.natAbs = 13293406466724593664 ∧
        ∃ e : Equiv.Perm I, gram Y = winner.submatrix e e := by
    obtain ⟨k,hk,eq⟩ := step_above sy 198087192575 (by omega)
    have c := candidate sy ny (fun e => by rw [e] at b;omega)
    rw [eq] at c
    exact Archive27.listed sy (listed (resume hr f) (valid_both _) ok c hk)
  have v := row s n big
  exact ⟨v.1,v.2,(row (trans_sign s) (trans_normal n) (by rw [det_transpose];exact big)).2⟩

end Global27.Spacing
