import Order27.LocalRat
import Order27.Invariant

/-! # Orthogonal reduction with a certified character

This is the character-parametric counterpart of Orthogonal and Invariant.
It uses the same row operations and the previously proved identities
for deleting a pivot and comparing weighted sums.
-/
namespace Order27.Local.Character
open Three (Rows replace sum_change pivot_identity nonempty_row pivot_row delete_pivot sum_drop)

variable (C : Character)
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

theorem pivot_mark {a b u v t : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ≠ 0) (hv : v ≠ 0) (eq : t = a*u^2+b*v^2) :
    C.mark a + C.mark b = C.mark t + C.mark (a*b*t) := by
  have ax := mul_pos ha (sq_pos_of_ne_zero hu)
  have by' := mul_pos hb (sq_pos_of_ne_zero hv)
  have pos : 0 < t := eq.symm ▸ add_pos ax by'
  have r := C.binary ax by'
  rw [← eq,C.mul_sq ha hu,C.mul_sq hb hv,
    show a*u^2*(b*v^2)*t = a*b*t*(u*v)^2 by ring,
    C.mul_sq (mul_pos (mul_pos ha hb) pos) (mul_ne_zero hu hv)] at r
  exact r

variable {d : ι → ℚ} {w : κ → ℚ} {X : ι → κ → ℚ} {i : ι} {p q : κ}

theorem eliminate (h : Rows d w X) (pw : ∀ j, 0 < w j) (ne : p ≠ q)
    (hp : X i p ≠ 0) (hq : X i q ≠ 0) :
    ∃ (w' : κ → ℚ) (Y : ι → κ → ℚ),
      (∀ j, 0 < w' j) ∧ Rows d w' Y ∧ Y i p ≠ 0 ∧ Y i q = 0 ∧
      (∀ k, k ≠ p → k ≠ q → Y i k = X i k) ∧
      (∑ j, C.mark (w j)) = ∑ j, C.mark (w' j) := by
  let a := w p
  let b := w q
  let u := X i p
  let v := X i q
  let t := a*u^2+b*v^2
  have pos : 0 < t := add_pos (mul_pos (pw p) (sq_pos_of_ne_zero hp))
    (mul_pos (pw q) (sq_pos_of_ne_zero hq))
  let w' := replace p q t (a*b*t) w
  let Y (j : ι) := replace p q ((a*u*X j p + b*v*X j q)/t)
    ((u*X j q - v*X j p)/t) (X j)
  refine ⟨w',Y,?_,?_,?_,?_,?_,?_⟩
  · intro j
    unfold w' replace
    split
    · exact pos
    split
    · exact mul_pos (mul_pos (pw p) (pw q)) pos
    · exact pw j
  · intro r s
    rw [← h r s]
    apply sum_change ne
    · intro k kp kq
      simp [Y,w',replace,kp,kq]
    · simp only [Y,w',replace,ite_eq_right ne.symm]
      exact pivot_identity a b u v t _ _ _ _ rfl pos.ne'
  · have num : a*u*X i p + b*v*X i q = t := by unfold t u v; ring
    simp [Y,replace,num,pos.ne']
  · simp [Y,replace,ne.symm,u,v,mul_comm]
  · intro k kp kq
    simp [Y,replace,kp,kq]
  · apply sum_change ne
    · intro k kp kq
      simp [w',replace,kp,kq]
    · simp only [w',replace,ite_eq_right ne.symm]
      exact C.pivot_mark (pw p) (pw q) hp hq rfl

theorem concentrate (h : Rows d w X) (pw : ∀ j, 0 < w j) (hp : X i p ≠ 0)
    (s : Finset κ) (miss : p ∉ s) :
    ∃ (w' : κ → ℚ) (Y : ι → κ → ℚ),
      (∀ j, 0 < w' j) ∧ Rows d w' Y ∧ Y i p ≠ 0 ∧
      (∀ k ∈ s, Y i k = 0) ∧ (∑ j, C.mark (w j)) = ∑ j, C.mark (w' j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w,X,pw,h,hp,by simp,rfl⟩
  | @insert q s hq ih =>
    have away : p ∉ s := fun e => miss (Finset.mem_insert_of_mem e)
    have ne : p ≠ q := by rintro rfl; exact miss (Finset.mem_insert_self _ _)
    obtain ⟨u,Z,pu,r,nz,zero,sg⟩ := ih away
    by_cases val : Z i q = 0
    · refine ⟨u,Z,pu,r,nz,?_,sg⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with e|e
      · exact e.symm ▸ val
      · exact zero k e
    obtain ⟨u',Z',pu',r',nz',killed,same,total⟩ := C.eliminate r pu ne nz val
    refine ⟨u',Z',pu',r',nz',?_,sg.trans total⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with e|e
    · exact e.symm ▸ killed
    · have kp : k ≠ p := by rintro rfl; exact away e
      have kq : k ≠ q := by rintro rfl; exact hq e
      exact (same _ kp kq).trans (zero _ e)

variable [Fintype ι]
open Matrix

theorem invariant (r : Rows d w X) (pd : ∀ j, 0 < d j) (pw : ∀ k, 0 < w k)
    (size : Fintype.card ι = Fintype.card κ) :
    (∑ j, C.mark (d j)) = ∑ k, C.mark (w k) := by
  generalize count : Fintype.card ι = n
  induction n generalizing ι κ with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp count
    have := Fintype.card_eq_zero_iff.mp (size.symm.trans count)
    simp
  | succ n ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    obtain ⟨p,ne⟩ := nonempty_row r pd i
    obtain ⟨u,Y,pu,z,nz,hz,total⟩ := C.concentrate r pw ne (Finset.univ.erase p)
      (Finset.notMem_erase _ _)
    have diag := pivot_row z hz i
    rw [ite_eq_left rfl, mul_assoc, ← sq] at diag
    have key : C.mark (d i) = C.mark (u p) := by rw [← diag,C.mul_sq (pu p) nz]
    have left := drop_card i
    have right := drop_card p
    have eq := ih (delete_pivot z pu nz hz) (fun j => pd j) (fun k => pu k)
      (by omega) (by omega)
    rw [total,sum_drop i (fun j => C.mark (d j)),sum_drop p (fun k => C.mark (u k)),key]
    exact congrArg (· + C.mark (u p)) eq

theorem diagonal_zero (pos : ∀ i, 0 < d i) (fact : RationalGram (diagonal d)) :
    (∑ i, C.mark (d i)) = 0 := by
  obtain ⟨X,hx⟩ := fact
  have r : Rows d (fun _ : ι => 1) (fun i k => X i k) := by
    intro i j
    have e := congrArg (fun A : Mat ι => A i j) hx
    simpa only [diagonal_apply,Matrix.mul_apply,transpose_apply,one_mul] using e.symm
  simpa [C.mark_one] using C.invariant r pos (fun _ => by norm_num) rfl

end Order27.Local.Character
