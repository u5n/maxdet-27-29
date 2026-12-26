import Order27.Orthogonal
import Order27.Upper

/-! # The residue of a positive diagonal rational Gram is zero

Here and below all "residues" in the three-adic invariant take values
in the additive group Fin 4. A diagonalization certificate can be
checked in the original coordinates by matrix multiplication.
-/
namespace Order27.Three
open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sum_drop {α : Type} [AddCommMonoid α] (i : ι) (f : ι → α) :
    ∑ j, f j = (∑ j : Drop i, f j) + f i := by
  rw [← Equiv.sum_comp (oneEquiv i) f,Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit)]
  rfl

variable {d : ι → ℚ} {w : κ → ℚ} {X : ι → κ → ℚ} {i : ι} {p : κ}

omit [Fintype ι] [DecidableEq κ] in
theorem nonempty_row (r : Rows d w X) (pd : ∀ j, 0 < d j) (i : ι) :
    ∃ k, X i k ≠ 0 := by
  by_contra! hz
  have e := r i i
  simp [hz] at e
  exact (pd i).ne e

omit [Fintype ι] in
theorem pivot_row (r : Rows d w X) (hz : ∀ k ∈ Finset.univ.erase p, X i k = 0)
    (j : ι) : w p * X i p * X j p = if i = j then d i else 0 := by
  rw [← r i j]
  symm
  apply Finset.sum_eq_single_of_mem p (Finset.mem_univ _)
  intro k hk ne
  rw [hz k (Finset.mem_erase.mpr ⟨ne,hk⟩),mul_zero,zero_mul]

omit [Fintype ι] in
theorem delete_pivot (r : Rows d w X) (pw : ∀ k, 0 < w k)
    (nz : X i p ≠ 0) (hz : ∀ k ∈ Finset.univ.erase p, X i k = 0) :
    Rows (fun j : Drop i => d j) (fun k : Drop p => w k)
      (fun (j : Drop i) (k : Drop p) => X j k) := by
  intro j l
  have vp := pivot_row r hz j
  rw [ite_eq_right (Ne.symm j.property)] at vp
  have ej : X j p = 0 := (mul_eq_zero.mp vp).resolve_left (mul_ne_zero (pw p).ne' nz)
  have e := r j l
  rw [sum_drop p,ej,mul_zero,zero_mul,add_zero] at e
  simpa only [Subtype.val_inj] using e

/-- The invariant of any two positive rational diagonal forms related by
a square change of coordinates is the same. No local field is imported. -/
theorem invariant (r : Rows d w X) (pd : ∀ j, 0 < d j) (pw : ∀ k, 0 < w k)
    (size : Fintype.card ι = Fintype.card κ) :
    (∑ j, mark (d j)) = ∑ k, mark (w k) := by
  generalize count : Fintype.card ι = n
  induction n generalizing ι κ with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp count
    have := Fintype.card_eq_zero_iff.mp (size.symm.trans count)
    simp
  | succ n ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    obtain ⟨p,ne⟩ := nonempty_row r pd i
    obtain ⟨u,Y,pu,z,nz,hz,total⟩ := concentrate r pw ne (Finset.univ.erase p)
      (Finset.notMem_erase _ _)
    have diag := pivot_row z hz i
    rw [ite_eq_left rfl, mul_assoc, ← sq] at diag
    have key : mark (d i) = mark (u p) := by rw [← diag,Three.mul_sq (pu p) nz]
    have left := drop_card i
    have right := drop_card p
    have eq := ih (delete_pivot z pu nz hz) (fun j => pd j) (fun k => pu k)
      (by omega) (by omega)
    rw [total,sum_drop i (fun j => mark (d j)),sum_drop p (fun k => mark (u k)),key]
    exact congrArg (· + mark (u p)) eq

theorem diagonal_zero (pos : ∀ i, 0 < d i) (fact : RationalGram (diagonal d)) :
    (∑ i, mark (d i)) = 0 := by
  obtain ⟨X,hx⟩ := fact
  have r : Rows d (fun _ : ι => 1) (fun i k => X i k) := by
    intro i j
    have e := congrArg (fun A : Mat ι => A i j) hx
    simpa only [diagonal_apply,Matrix.mul_apply,transpose_apply,one_mul] using e.symm
  simpa [mark_one] using invariant r pos (fun _ => by norm_num) rfl

/-- A certificate consists of a rational congruence onto a positive
diagonal form and the sum of its one-dimensional marks. -/
def Certificate (A : Mat ι) (s : Fin 4) : Prop :=
  ∃ (P : Mat ι) (d : ι → ℚ), (∀ i, 0 < d i) ∧
    P * A * Pᵀ = diagonal d ∧ (∑ i, mark (d i)) = s

theorem Certificate.zero {A : Mat ι} {s : Fin 4} (c : Certificate A s)
    (fact : RationalGram A) : s = 0 := by
  obtain ⟨P,b,pb,eq,rfl⟩ := c
  obtain ⟨Y,rfl⟩ := fact
  apply diagonal_zero pb
  refine ⟨P*Y,?_⟩
  rw [← eq,transpose_mul]
  simp only [Matrix.mul_assoc]

end Order27.Three
