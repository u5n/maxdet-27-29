import Global27.Values
import Global27.Plan

/-!
# Checking terminal jobs independently

Each job contains just the two packed arrays, the width, the determinant
and a single threshold. It supplies no list of valid profiles or pairs.
The second threshold is recomputed internally. The order-25 layer can be
checked on jobs in different batches, with independent proof terms.
-/
namespace Global27.Packed
open Exact Matrix
open Archive27 (Listed archive)
open Spacing (Faces Complete)

structure Ticket where
  box : Box
  lo : ℕ

namespace Ticket

def source (t : Ticket) := t.box.small
def primaryList (t : Ticket) := t.box.samples t.lo

def floor2 (t : Ticket) :=
  (cut*t.box.det/peaks t.primaryList).toNat

def faces (t : Ticket) : Faces :=
  ⟨t.primaryList,if t.primaryList.isEmpty then [] else t.box.samples t.floor2⟩

def valid (t : Ticket) :=
  t.box.r == 25 && t.box.ready &&
    Box.gateOk (primary 25 t.box.det) t.lo &&
    (t.primaryList.isEmpty ||
      Box.gateOk (secondary t.box.det (peaks t.primaryList)) t.floor2)

def discharge (t : Ticket) :=
  t.valid &&
    (Spacing.run t.box.g t.faces).all (accepts (Std.TreeSet.ofList targets))

variable {t : Ticket} {G : Sq 27} {s : Set27} {f : Fin 25 → I}

theorem complete (ok : t.valid=true) (h : Good t.box.g 25) :
    Complete t.box.g t.faces := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true_iff,beq_iff_eq] at ok
  obtain ⟨⟨⟨r,hp⟩,first⟩,second⟩ := ok
  have good : Good t.box.g t.box.r := r.symm ▸ h
  have det : (setup t.box.g 25).det=t.box.det := by
    rw [(setup_valid h).det,Box.final_det hp good,r]
  constructor
  · rw [det]
    exact Box.filled r hp good first
  intro yes
  have ne : t.primaryList.isEmpty ≠ true := fun q => yes (List.isEmpty_iff.mp q)
  rw [det]
  change Spacing.CompleteAt t.box.g (secondary t.box.det (peaks t.primaryList))
    (if t.primaryList.isEmpty then [] else t.box.samples t.floor2)
  rw [ite_eq_right ne]
  exact Box.filled r hp good (second.resolve_left ne)

theorem source_eq (t : Ticket) (ok : t.discharge=true) :
    t.box.g = unpack 25 t.source := by
  have q := (Bool.and_eq_true_iff.mp ok).1
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at q
  rw [←q.1.1.1]
  rfl

end Ticket

def Closed (A : List ℕ) : Prop :=
  ∀ x ∈ A, ∃ t : Ticket, t.source=x ∧ t.discharge=true

theorem batch {A : List ℕ} {jobs : List Ticket}
    (ok : (jobs.map Ticket.source == A && jobs.all Ticket.discharge)=true) : Closed A := by
  rw [Bool.and_eq_true,beq_iff_eq] at ok
  intro x m
  rw [←ok.1] at m
  obtain ⟨t,h,e⟩ := List.mem_map.mp m
  exact ⟨t,e,List.all_eq_true.mp ok.2 t h⟩

theorem append {A B : List ℕ} (l : Closed A) (r : Closed B) : Closed (A++B) := by
  intro x h
  rcases List.mem_append.mp h with a|b
  · exact l _ a
  exact r _ b

theorem sublist {A B : List ℕ} (ready : Closed B) (h : included A B = true) : Closed A :=
  fun _ m => ready _ (incl h m)

variable {A : List ℕ} {G : Sq 27} {k : ℕ}

theorem ticket_listed (frontier : Frontier 25 A) (closed : Closed A)
    (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) : Listed archive G := by
  have high := over c hk
  have p := rare c hk
  obtain ⟨s,i,j,t⟩ := Exact.coverage (by decide) c.pd c.sym high
  obtain ⟨x,m,f,h⟩ := frontier c p t.route (by have := t.size;omega)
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

theorem ticket_optimal (f : Frontier 25 A) (h : Closed A) :
    Exact.Optimal 27 13293406466724593664 :=
  Archive27.optimal_of_coverage (fun _ hk _ c => ticket_listed f h c hk.le)

end Global27.Packed
