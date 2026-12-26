import Global27.Natural

/-! # The threshold on a prefix and the complete deletion test -/
namespace Global27.Packed.Box
open Exact Matrix
open Archive27 (lane)
variable {p : Box} {x : Vec} {i lo : ℕ}

def threshold (p : Box) (lo i : ℕ) := (lo * p.cost0 (i+1)/p.det.toNat+1)*p.cost0 i

theorem pos_value (g : Good p.g p.r) (pos : 0 < value p.g p.r x) (hi : i ≤ p.r) :
    0 < value p.g i x := by
  have t := (mul_pos pos (g.down hi).pos).trans_le (value_le g hi x)
  exact pos_of_mul_pos_left t g.pos.le

theorem detNat (h : p.ready=true) (g : Good p.g p.r) :
    (p.det.toNat:ℤ) = (mat p.g p.r).det := by
  rw [final_det h g,Int.toNat_of_nonneg g.pos.le]

theorem lowerNat (h : p.ready=true) (g : Good p.g p.r)
    (high : (lo:ℤ) < value p.g p.r x) (hi : i ≤ p.r) :
    lo * p.cost0 i / p.det.toNat < (value p.g i x).toNat := by
  have pos : 0 < p.det.toNat := by
    have := detNat h g
    have := g.pos
    omega
  rw [Nat.div_lt_iff_lt_mul pos]
  apply Int.ofNat_lt.mp
  have yes := (mul_lt_mul_of_pos_right high (g.down hi).pos).trans_le (value_le g hi x)
  rw [Nat.cast_mul,Nat.cast_mul,cost h g hi,detNat h g,
    Int.toNat_of_nonneg (pos_value g (by omega) hi).le]
  exact yes

theorem amount_eq (h : p.ready=true) (g : Good p.g p.r) (b : Band p.r x)
    (pos : 0 < value p.g p.r x) (hi : i < p.r) :
    p.amount i (p.packed x i) (weight (payload x) i) (value p.g i x).toNat (payload x i) =
      p.cost0 i*(value p.g (i+1) x).toNat := by
  unfold amount
  dsimp only
  apply Nat.sub_eq_of_eq_add
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,cost h g hi.le,cost h g hi,
    Int.toNat_of_nonneg (pos_value g pos hi.le).le,
    Int.toNat_of_nonneg (pos_value g pos hi).le,
    prefix_square h g b hi,value_succ (g.down hi)]
  ring

def finalCheck (p : Box) (w m e : ℕ) :=
  let t := p.big*w
  all p.r fun i =>
    let z := mag (lane p.w t (p.off (p.r+i))+p.bias0)
      (p.quota (p.r+i)+p.center*m)
    decide ((p.a i i).toNat*e+z*z ≤ p.det.toNat*p.det.toNat) ||
      decide (p.a i i < 0)

theorem complete_dot (h : p.ready=true) (g : Good p.g p.r)
    (b : Band p.r x) (j : Fin p.r) :
    (↑(lane p.w (p.big * p.packed x p.r) (p.off (p.r+j.val)) + p.bias0):ℤ) -
      ↑(p.quota (p.r+j.val) + p.center * weight (payload x) p.r) =
      ((mat p.g p.r).adjugate *ᵥ proj x p.r) j := by
  rw [packed,rawEvaluation (i:=p.r+j.val) h (Nat.zero_lt_of_lt j.isLt) (by unfold count;omega)
    (fun _ hk => payload_bound b hk)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [letter_eq b k.isLt,add_sub_cancel_right]
  exact congrArg (· * x k) (adjugate h g j k)

theorem final_pass (h : p.ready=true) (g : Good p.g p.r)
    (b : Band p.r x) (pos : 0 < value p.g p.r x) (t : Top p.g p.r x) :
    p.finalCheck (p.packed x p.r) (weight (payload x) p.r) (value p.g p.r x).toNat = true := by
  simp only [finalCheck,all_true,Bool.or_eq_true,decide_eq_true_eq]
  intro i hi
  let j : Fin p.r := ⟨i,hi⟩
  rcases lt_or_ge (p.a i i) 0 with neg|ok
  · exact Or.inr neg
  left
  apply Int.ofNat_le.mp
  rw [Nat.cast_add,Nat.cast_mul,mag_sq,Int.toNat_of_nonneg ok,Int.toNat_of_nonneg pos.le,
    Nat.cast_mul,detNat h g,complete_dot h g b j,
    show p.a i i = _ from adjugate h g j j,
    show value p.g p.r x = _ from (eval_border g.pos.ne' (proj x p.r)).symm,
    ←update_diag g.pos.ne' g.sym]
  exact mul_le_mul_of_nonneg_left (t j) g.pos.le

end Global27.Packed.Box
