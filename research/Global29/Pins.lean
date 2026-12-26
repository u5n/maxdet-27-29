import Global29.Pivots

/-!
# Verifying coordinate vectors in the row span of the exposed shift

Each row of the proposed certificate is an integer linear combination
of deviations. A blank row removes its constant component.
-/
namespace Global29
open Exact Matrix Upper29

variable {r f n i bits : ℕ} {g : Raw} {X : Sq 29} {R : FSet} {w : Fin r → I}

theorem coordinates (place : Place (gram X) R (g.mat r) w) {x : Fin r}
    (u : Fin r → ℚ)
    (eq : ∀ y, ∑ k : Fin r, u k * A X (w k) (w y) = if x=y then 1 else 0) :
    Pinned (A X) R (w x) := by
  classical
  refine ⟨Function.extend w u 0,?_⟩
  intro j hj
  obtain ⟨y,rfl⟩ := (place.range _).mp hj
  rw [← Finset.sum_coe_sort R,← Equiv.sum_comp place.index]
  change (∑ k : Fin r, Function.extend w u 0 (w k) * A X (w k) (w y)) =
    if w x=w y then 1 else 0
  simp only [place.inj.extend_apply,place.inj.eq_iff,eq]

theorem exposed (place : Place (gram X) R (g.mat r) w) (x y : Fin r) :
    A X (w x) (w y) = 1+4*(value (g.col y) x : ℚ) := by
  simp only [A,rat,Matrix.map_apply,Int.coe_castRingHom,Fibre.shift,Matrix.of_apply,
    place.inj.eq_iff,place.cell,Raw.mat,Raw.cell,Fin.val_inj]
  push_cast
  ring

theorem sum_div_inv {ι : Type} [Fintype ι] (v : ι → ℚ) (q : ℚ) :
    (∑ i, v i) / q = ∑ i, v i / q := by simp [div_eq_mul_inv,Finset.sum_mul]

theorem pin_sparse (place : Place (gram X) R (g.mat r) w) (fp : 0 < f)
    (h : blank g f = true) (size : f+n=r) {x : Fin r}
    (u : ℕ → ℤ) (outside : ∀ k, r ≤ k → u k = 0)
    (nonzero : applySparse u (g.col x) ≠ 0)
    (vanish : ∀ y : Fin r, x ≠ y → applySparse u (g.col y) = 0) :
    Pinned (A X) R (w x) := by
  let zero : Fin r := ⟨0,by omega⟩
  let q := (applySparse u (g.col x):ℚ)
  let S := ∑ k : Fin r, (u k:ℚ)
  have qp : 4*q ≠ 0 := mul_ne_zero (by norm_num) (by unfold q;exact_mod_cast nonzero)
  let z (k : Fin r) := ((u k:ℚ) - if zero=k then S else 0)/(4*q)
  refine coordinates place z ?_
  intro y
  have col : A X (w zero) (w y) = 1 := by
    have sym : A X (w zero) (w y) = A X (w y) (w zero) := by
      simp [A,rat,Fibre.shift,gram,Matrix.mul_apply,mul_comm,eq_comm]
    rw [sym,exposed place,anchor h zero fp]
    simp [value,applySparse]
  have line : ∑ k : Fin r, (u k:ℚ)*A X (w k) (w y) =
      S + 4*(applySparse u (g.col y):ℚ) := by
    rw [← sparse_lemma _ outside,Int.cast_sum,Finset.mul_sum]
    unfold S
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [exposed place,Int.cast_mul]
    ring
  have val (k : Fin r) :
      z k*A X (w k) (w y) =
      ((u k:ℚ)*A X (w k) (w y) - if zero=k then S*A X (w k) (w y) else 0) / (4*q) := by
    unfold z
    rw [div_mul_eq_mul_div,sub_mul,ite_mul,zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => val k),← sum_div_inv,Finset.sum_sub_distrib,line,
    Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _),col,mul_one,add_sub_cancel_left]
  split
  next e => subst y;exact div_self qp
  next e => rw [vanish y e];simp

def back (size : f+n=r) (k : Fin n) : Fin r := ⟨f+k,by omega⟩

theorem back_inj (size : f+n=r) : Function.Injective (back size) := by
  intro i j eq
  have z := congrArg Fin.val eq
  exact Fin.ext (Nat.add_left_cancel z)

theorem pin_one (place : Place (gram X) R (g.mat r) w) (fp : 0 < f)
    (h : blank g f = true) (size : f+n=r)
    (i : Fin n) (ok : pinned g f n bits i = true) :
    Pinned (A X) R (w (back size i)) := by
  let u := pinch f n (patch bits n i)
  have out (k : ℕ) (hk : r ≤ k) : u k = 0 := by
    exact ite_eq_right (by omega)
  unfold pinned at ok
  have p := every_iff.mp ok
  apply pin_sparse place fp h size u out
  · have a := p i i.isLt
    simp only [↓reduceIte,decide_eq_true_eq] at a
    exact a
  intro y ne
  by_cases small : y.val < f
  · rw [anchor h _ small];rfl
  have e : i.val ≠ y.val-f := by
    intro bad
    apply ne
    apply Fin.ext
    change f+i.val = y.val
    omega
  have a := p (y.val-f) (by omega)
  simp only [ite_eq_right e,beq_iff_eq,Nat.add_sub_of_le (not_lt.mp small)] at a
  exact a

theorem pin_set (place : Place (gram X) R (g.mat r) w) (fp : 0 < f)
    (h : blank g f = true) (size : f+n=r)
    (ok : supports g f n bits = true) :
    ∃ U ⊆ R, U.card = (active n bits).length ∧ ∀ i ∈ U, Pinned (A X) R i := by
  let s := (active n bits).toFinset
  let v (i : ℕ) := if hi : i<n then w (back size ⟨i,hi⟩) else (0:I)
  have small (i) (hi : i ∈ s) : i<n :=
    List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  have inj : Set.InjOn v (s:Set ℕ) := by
    intro i hi j hj eq
    rw [show v i = _ from dite_eq_left (small i hi),show v j = _ from dite_eq_left (small j hj)] at eq
    exact congrArg Fin.val (back_inj size (place.inj eq))
  refine ⟨s.image v,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    unfold v
    rw [dite_eq_left (small _ hi)]
    exact place.mem _
  · rw [Finset.card_image_of_injOn inj]
    exact List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  unfold v
  rw [dite_eq_left (small _ hi)]
  exact pin_one place fp h size _ (List.all_eq_true.mp ok i (List.mem_toFinset.mp hi))

#check pin_set
#print axioms pin_set
end Global29
