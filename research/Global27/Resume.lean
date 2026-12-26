import Global27.Harvest
import Global27.Pass

/-!
# Closing any checked initial segment into the original global target

A compact frontier can replace all the levels up to and including it.
No assertion about subsequent levels is included in its definition.
-/
namespace Global27.Packed
open Exact Matrix
open Archive27 (winner)

def step (r : ℕ) (L : List Block) :=
  distinct (L.flatMap fun g => children g r)

def run (r : ℕ) (L : List Block) : ℕ → List Block
  | 0 => L
  | k+1 => run (r+1) (step r L) k

def finishFrom (r : ℕ) (A : List ℕ) :=
  run r (A.map (unpack r)) (25-r)

def remainder (r : ℕ) (A : List ℕ) := audit25 (finishFrom r A)

variable {r : ℕ} {L : List Block} {A : List ℕ} {X : Sq 27}

theorem decode (h : Frontier r A) : Roots r (A.map (unpack r)) := by
  intro d G s c p path card
  obtain ⟨b,hb,v⟩ := h c p path card
  exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,v⟩

theorem grow (a : Roots r L) : Roots (r+1) (step r L) := by
  intro d G s c p path eq
  cases path with
  | start => simp at eq
  | grow s j prev gr test =>
    rw [Finset.card_insert_of_notMem gr.1] at eq test
    have card := Nat.succ.inj eq
    have le := Finset.card_le_univ (insert j s)
    rw [Finset.card_insert_of_notMem gr.1,Fintype.card_fin,card] at le
    rw [card,show 27-(r+1)=26-r by omega,show 26-r+1=27-r by omega] at test
    obtain ⟨g,mg,f,pf⟩ := a c p prev card
    obtain ⟨b,h,u⟩ := pf.child c p gr test
    exact ⟨b,mem_distinct.mpr (List.mem_flatMap.mpr ⟨g,mg,h⟩),u⟩

theorem further (a : Roots r L) (k : ℕ) : Roots (r+k) (run r L k) := by
  induction k generalizing r L with
  | zero => exact @a
  | succ k ih =>
    rw [run,show r+(k+1)=r+1+k by omega]
    exact ih (grow a)

theorem resume (hr : r ≤ 25) (h : Frontier r A) : Roots 25 (finishFrom r A) := by
  have v : Roots (r+(25-r)) (run r (A.map (unpack r)) (25-r)) := further (decode h) _
  rw [Nat.add_sub_of_le hr] at v
  exact @v

theorem remaining_optimal (hr : r ≤ 25) (h : Frontier r A) (check : remainder r A = true) :
    Exact.Optimal 27 13293406466724593664 :=
  optimal25 (resume hr h) check

theorem remaining_rigidity (hr : r ≤ 25) (h : Frontier r A) (check : remainder r A = true)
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
    exact Archive27.listed sy (listed25 (resume hr h) check c hk)
  have v := row s n big
  exact ⟨v.1,v.2,(row (trans_sign s) (trans_normal n) (by rw [det_transpose];exact big)).2⟩

end Global27.Packed
