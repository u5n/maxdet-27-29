import Global27.Levels11
import Global27.Branches
import Cover.Maximum

/-!
# Last complete layer of the checked search

Both the arithmetic and the sign-matrix results below use the original
cutoff. The last two pairs of theorems have a remaining premise. One
version asks for a Boolean calculation, the other permits separate jobs
or a proof exploiting structural restrictions.
-/
namespace Global27.Checkpoint
open Exact Matrix
open Packed Packed.Pages
open Upper29.Cover (Maximum)
variable {G X : Sq 27} {s : Set27} {k : ℕ}

theorem count : Level11.length=890 := by decide +kernel

theorem maximum (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k)
    (card : s.card=11) (h : Maximum G s) : Held G s 11 Level11 :=
  frontier11 c (rare c hk) (h.reach c (over c hk)) card

theorem every (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) :
    ∃ s, Active G s ∧ Reach G cut s ∧ s.card=11 ∧ Held G s 11 Level11 := by
  obtain ⟨t,h,m,e⟩ := (active c (over c hk)).atLevel (r:=11) .start (by simp) (by decide)
  exact ⟨t,h,m,e,frontier11 c (rare c hk) m e⟩

theorem compute_optimal (ok : Spacing.closeFrom 11 Level11=true) :
    Exact.Optimal 27 13293406466724593664 :=
  Spacing.optimal (by decide) frontier11 ok

theorem compute_rigidity (ok : Spacing.closeFrom 11 Level11=true)
    (s : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs) :
    X.det.natAbs=13293406466724593664 ∧
    (∃ e : Equiv.Perm I, gram X=Archive27.winner.submatrix e e) ∧
    (∃ e : Equiv.Perm I, gram Xᵀ=Archive27.winner.submatrix e e) :=
  Spacing.rigidity (by decide) frontier11 ok s n big

theorem verify_optimal (jobs : Solved 11 Level11) :
    Exact.Optimal 27 13293406466724593664 :=
  solved_optimal (by decide) frontier11 jobs

theorem verify_rigidity (jobs : Solved 11 Level11)
    (s : Signs X) (n : Normal X) (big : 13293406466724593664 ≤ X.det.natAbs) :
    X.det.natAbs=13293406466724593664 ∧
    (∃ e : Equiv.Perm I, gram X=Archive27.winner.submatrix e e) ∧
    (∃ e : Equiv.Perm I, gram Xᵀ=Archive27.winner.submatrix e e) :=
  solved_rigidity (by decide) frontier11 jobs s n big

end Global27.Checkpoint
