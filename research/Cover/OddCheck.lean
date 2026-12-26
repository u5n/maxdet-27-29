import Cover.OddKernel
import Cover.OddLift
import Upper29.Algebra

/-!
# The checked odd-vector criterion with an exact determinant label
-/
namespace Upper29.Cover.OddLift
open Exact Matrix

variable {t : Trial} {X : Sq 29} {L : List Trial}

theorem Trial.reject (ok : t.test = true) (s : Signs X)
    (label : |X.det| = 2^28*t.k) : gram X ≠ t.raw.mat 29 := by
  simp only [Trial.test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨pos,odd⟩,div⟩,small⟩ := ok
  let a : Z 29 := fun i => t.a i
  let b : Z 29 := fun i => t.b i
  have ta : ∀ i, 29 ≤ i → t.a i = 0 := fun i h => ite_eq_right (not_lt.mpr h)
  have tv : ∀ i, 29 ≤ i → t.v i = 0 := by
    intro i h
    simp [Trial.v,Trial.a,Trial.b,not_lt.mpr h]
  apply rejects (n:=27) (a:=a) (b:=b) s label pos.ne'
  · intro i
    have q := every_iff.mp div _ i.isLt
    rw [beq_iff_eq,← Int.dvd_iff_emod_eq_zero] at q
    exact (t.raw.rule i ta).symm ▸ q
  · rw [Int.odd_iff]
    rwa [total_fin] at odd
  rw [total_fin] at small
  apply lt_of_eq_of_lt _ small
  unfold Length dotProduct
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z => z*t.v i) (t.raw.rule i tv)

def Trial.item (t : Trial) := (t.number,t.k,t.raw.mat 29)

def Excludes (L : List Trial) : Prop :=
  ∀ {X : Sq 29} {i : ℕ} {k : ℤ}, Signs X → |X.det| = 2^28*k →
    (i,k,gram X) ∉ L.map Trial.item

theorem excludes (h : L.all Trial.test = true) : Excludes L := by
  intro X i k s label mem
  obtain ⟨t,m,e⟩ := List.mem_map.mp mem
  change (t.number,t.k,t.raw.mat 29) = (i,k,gram X) at e
  simp only [Prod.mk.injEq] at e
  rw [← e.2.1] at label
  exact Trial.reject (List.all_eq_true.mp h _ m) s label e.2.2.symm

end Upper29.Cover.OddLift
