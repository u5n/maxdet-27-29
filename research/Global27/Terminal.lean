import Global27.Align
import Global27.Reduced
import Archive27.Main

/-! # Reduction to a single closed, executable Boolean

This file derives the original upper bound and the normalized equality
structure from the value of the computation. It does not assert that the
computation has been checked. The generation theorems in Reduced are
unconditional.
-/
namespace Global27
open Matrix Exact
open Archive27 (archive Listed winner)

def entries (A : Sq 27) :=
  block 27 (fun i j => A (Fin.ofNat 27 i) (Fin.ofNat 27 j))

theorem reconstruct (A : Sq 27) : mat (entries A) 27 = A := by
  ext i j
  rw [mat,of_apply,entries,cell_block _ i.isLt j.isLt]
  have embed (k : I) : Fin.ofNat 27 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [embed,embed]

def targets := archive.map (fun a => entries a.2)

def audit := subset reduced targets

variable {G X : Sq 27} {L : List Block} {k : ℕ}

theorem listed_of_subset (ok : subset L targets = true) (h : Covers L G) :
    Listed archive G := by
  obtain ⟨g,m,e,ge⟩ := h
  obtain ⟨b,t,p,eq⟩ := subset_sound ok m
  obtain ⟨⟨i,A⟩,a,ha⟩ := List.mem_map.mp t
  change entries A = b at ha
  rw [←ha,reconstruct,←ge,submatrix_submatrix] at eq
  let u := p.trans e
  change G.submatrix u u = A at eq
  refine ⟨i,A,a,u.symm,?_⟩
  rw [←eq,submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id]

theorem listed (ok : audit = true) (c : Candidate G (2^26*k)) (hk : 198087192576 ≤ k) :
    Listed archive G := listed_of_subset ok (all_candidates c hk)

theorem coverage (ok : audit = true) : Archive27.Coverage :=
  fun _ hk _ c => listed ok c hk.le

theorem optimal (ok : audit = true) : Exact.Optimal 27 13293406466724593664 :=
  Archive27.optimal_of_coverage (coverage ok)

theorem rigidity (ok : audit = true) (s : Signs X) (n : Normal X)
    (big : 13293406466724593664 ≤ X.det.natAbs) :
    X.det.natAbs = 13293406466724593664 ∧
    (∃ e : Equiv.Perm I, gram X = winner.submatrix e e) ∧
    (∃ e : Equiv.Perm I, gram Xᵀ = winner.submatrix e e) := by
  obtain ⟨r,c⟩ := two_sides s n big
  have q := Archive27.listed s (listed_of_subset ok r)
  exact ⟨q.1,q.2,(Archive27.listed (trans_sign s) (listed_of_subset ok c)).2⟩

end Global27
