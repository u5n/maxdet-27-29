import Energy.Result
import Trine.Arithmetic
import Mathlib.RingTheory.PrincipalIdealDomain
import Panel26.Result

set_option maxHeartbeats 4000000

/-!
# Bounds and correctness for the five-moment calculation
-/
namespace Trine
open Scalar
variable {d a b s t : ℤ}

structure Feasible (d a b s t : ℤ) : Prop where
  start : 0 ≤ d
  finish : d ≤ 2
  first : 4 ≤ a
  second : 4 ≤ b
  left : |s| ≤ a+2*d
  right : |t| ≤ b+2*d
  both : 3*(|s|+|t|) ≤ 2*(a+b)+29+13*d
  low : 29*d ≤ 2*energy d a b s t
  high : energy d a b s t ≤ 62
  value : target (volume d a b s t)

namespace Feasible
variable (h : Feasible d a b s t)
include h

theorem swap : Feasible d b a t s := by
  have w : energy d b a t s = energy d a b s t := by unfold energy;ring
  have z : volume d b a t s = volume d a b s t := by unfold volume;ring
  refine ⟨h.start,h.finish,h.second,h.first,h.right,h.left,?_,?_,?_,?_⟩
  · rw [add_comm b,add_comm |t|];exact h.both
  · rw [w];exact h.low
  · rw [w];exact h.high
  rw [z];exact h.value

theorem reflect : Feasible d a b (-s) (-t) := by
  have w : energy d a b (-s) (-t) = energy d a b s t := by unfold energy;ring
  have z : volume d a b (-s) (-t) = volume d a b s t := by unfold volume;ring
  refine ⟨h.start,h.finish,h.first,h.second,?_,?_,?_,?_,?_,?_⟩
  · rw [abs_neg];exact h.left
  · rw [abs_neg];exact h.right
  · rw [abs_neg,abs_neg];exact h.both
  · rw [w];exact h.low
  · rw [w];exact h.high
  rw [z];exact h.value

theorem floor :
    (a-2*d)*(b-2*d)+29*d-2*d*d ≤ 62 := by
  have p := mul_le_mul h.left h.right (abs_nonneg _) ((abs_nonneg _).trans h.left)
  rw [← abs_mul,abs_le] at p
  have u := h.high
  unfold energy at u
  linarith only [p.1,u]

theorem small (ord : a ≤ b) : a ≤ 7 := by
  by_contra! big
  have f := h.floor
  have d0 := h.start
  have d3 := h.finish
  have q := mul_le_mul (show 8-2*d ≤ a-2*d by omega)
    (show 8-2*d ≤ b-2*d by omega) (by omega) (by omega)
  interval_cases d <;> norm_num at q f <;> linarith only [q,f]

set_option maxHeartbeats 1000000 in
theorem ceiling (ord : a ≤ b) : b ≤ 31 := by
  by_contra! big
  have e := h.high
  have p := h.both
  have u := h.first
  have v := h.small ord
  have x := h.start
  have y := h.finish
  have f := mul_le_mul_of_nonneg_left
    (show 3*|t| ≤ 2*(a+b)+29+13*d-3*|s| by omega) (abs_nonneg s)
  have g := mul_nonneg (sub_nonneg.mpr h.left)
    (show 0 ≤ 2*(a+b)+29+13*d-3*(a+2*d)-3*|s| by
      have := h.left
      omega)
  have k : 3*(|s| *|t|) ≤ (a+2*d)*(2*b-a+29+7*d) := by
    linarith only [f,g]
  rw [← abs_mul] at k
  unfold energy at e
  have l : 4*(a-d)*b+87*d+18*d*d-(a+2*d)*(29-a+7*d) ≤ 186 := by
    linarith only [e,k,neg_le_abs (s*t)]
  interval_cases d <;> interval_cases a <;> norm_num at l <;> omega

set_option maxHeartbeats 1000000 in
theorem impossible (ord : a ≤ b) (sign : 0 ≤ s) : False := by
  have d0 := h.start
  have d3 := h.finish
  have x := h.first
  have hi := h.small ord
  have m := h.ceiling ord
  have a1 := h.left
  have a2 := h.right
  have h1 := abs_le.mp a1
  have h2 := abs_le.mp a2
  have checked : run d = true := by
    interval_cases d
    · exact Scalar.zero
    · exact Scalar.one
    exact Scalar.two
  have found : row d a = true := List.all_eq_true.mp checked a (by simp;omega)
  have rowChecked : beginRow d a b = true := by
    have w := List.all_eq_true.mp found b.toNat (List.mem_range.mpr (by omega))
    rw [Int.toNat_of_nonneg (by omega)] at w
    exact w
  have pre : energy d a b (a+2*d) (-(b+2*d)) ≤ 62 := by
    have u := h.floor
    unfold energy
    linarith only [u]
  rw [beginRow,Bool.or_eq_true] at rowChecked
  have tests := rowChecked.resolve_left (fun c => (of_decide_eq_true c).elim ord.not_gt pre.not_gt)
  have test := List.all_eq_true.mp tests s.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg sign,tail,Bool.or_eq_true] at test
  have pre2 : energy d a b s (-(b+2*d)) ≤ 62 := by
    have u := h.high
    unfold energy at *
    linarith only [u,mul_le_mul_of_nonneg_left h2.1 sign]
  have rows := test.resolve_left (fun c => (of_decide_eq_true c).elim h1.2.not_gt pre2.not_gt)
  have endtest := List.all_eq_true.mp rows (t+(b+2*d)).toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg (by omega),add_sub_cancel_right,ends,
    decide_eq_true h.value,Bool.not_true,Bool.or_false,decide_eq_true_eq] at endtest
  have low := h.low
  have high := h.high
  have both := h.both
  have ss := le_abs_self s
  have tt := le_abs_self t
  have tn := neg_le_abs t
  omega

theorem fail : False := by
  rcases le_total a b with ord|ord
  · rcases le_total 0 s with sign|sign
    · exact h.impossible ord sign
    exact h.reflect.impossible ord (by omega)
  rcases le_total 0 t with sign|sign
  · exact h.swap.impossible ord sign
  exact h.swap.reflect.impossible ord (by omega)

end Feasible
end Trine

/-!
# An integral hyperbolic decomposition

After projecting off a unit anchor, a rank-three form has a residual
form H of rank at most two. A nonzero row with zero diagonal gives
an isotropic vector. We divide it by its content and use Bézout to
obtain two integer vectors x and y with H = xyᵀ + yxᵀ.
-/
namespace Trine
open Exact Matrix Finset
abbrev I := Fin 29
abbrev V := I → ℤ

def pairing (v w : V) := ∑ i, v i * w i

theorem even_form (H : Sq 29) (sym : ∀ i j, H j i = H i j)
    (ev : ∀ i, (2:ℤ) ∣ H i i) (w : V) :
    (2:ℤ) ∣ ∑ i, (∑ j, H i j * w j) * w i := by
  choose v hv using ev
  let f (i j : I) := H i j*w j*w i
  let g (i j : I) := if i < j then f i j else if i=j then v i*w i*w i else 0
  have e (i j : I) : f i j = g i j + g j i := by
    have q : f j i = f i j := by unfold f;rw [sym i j];ring
    rcases lt_trichotomy i j with z|z|z
    · simp [g,z,z.not_gt,z.ne.symm]
    · subst j;simp [g,f,hv];ring
    simp [g,z,z.not_gt,z.ne.symm,q]
  refine ⟨∑ i, ∑ j, g i j,?_⟩
  simp only [Finset.sum_mul]
  change ∑ i, ∑ j, f i j = _
  simp only [e,Finset.sum_add_distrib]
  rw [two_mul,Finset.sum_comm (f:=fun i j => g j i)]

def relation (H : Sq 29) (u : V) : Prop := ∀ p q a b,
  u p*u q*H a b = u q*H p b*u a+u p*H a q*u b-u a*u b*H p q

theorem primitive (H : Sq 29) {u : V} (nonzero : ∃ i, u i ≠ 0)
    (h : relation H u) : ∃ x w : V, relation H x ∧ pairing x w = 1 := by
  let g := Finset.univ.gcd u
  have fac (i : I) : ∃ v : ℤ, u i = g*v :=
    Finset.gcd_dvd (Finset.mem_univ i)
  choose x hx using fac
  have nz : g ≠ 0 := by
    obtain ⟨i,m⟩ := nonzero
    intro e
    exact m (by rw [hx,e,zero_mul])
  obtain ⟨w,hw⟩ := Finset.gcd_eq_sum_mul Finset.univ u
  refine ⟨x,w,?_,?_⟩
  · intro p q a b
    have f := h p q a b
    simp only [hx] at f
    apply mul_left_cancel₀ (mul_ne_zero nz nz)
    linear_combination f
  apply mul_left_cancel₀ nz
  unfold pairing
  rw [mul_one,Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,← hx]).trans hw.symm

set_option maxHeartbeats 1600000 in
theorem split_form (H : Sq 29) (sym : ∀ i j, H j i = H i j)
    (ev : ∀ i, (2:ℤ) ∣ H i i) {u : V}
    (nonzero : ∃ i, u i ≠ 0) (h : relation H u) :
    ∃ x y : V, ∀ i j, H i j = x i*y j+y i*x j := by
  obtain ⟨x,w,rel,one⟩ := primitive H nonzero h
  let z (i : I) := ∑ j, H i j*w j
  obtain ⟨c,hc⟩ := even_form H sym ev w
  change pairing z w = 2*c at hc
  refine ⟨x,fun i => z i-c*x i,?_⟩
  intro a b
  have step (p : I) :
      x p*H a b = H p b*x a+x p*z a*x b-x a*x b*z p := by
    have point (q : I) :
        x p*H a b*(x q*w q) = H p b*x a*(x q*w q)+x p*x b*(H a q*w q)-
          x a*x b*(H p q*w q) := by
      linear_combination w q * rel p q a b
    have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun q _ => point q)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at s
    change x p*H a b*pairing x w = H p b*x a*pairing x w+x p*x b*z a-x a*x b*z p at s
    rw [one] at s
    linear_combination s
  have point (p : I) : H a b*(x p*w p) =
      x a*(H b p*w p)+z a*x b*(x p*w p)-x a*x b*(z p*w p) := by
    rw [sym p b]
    linear_combination w p * step p
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _ => point p)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at s
  change H a b*pairing x w = x a*z b+z a*x b*pairing x w-x a*x b*pairing z w at s
  rw [one,hc] at s
  linear_combination s

end Trine

/-!
# A unit anchor for a normalized threshold Gram
-/
namespace Trine
open Matrix Exact Fibre Finset Energy

abbrev A (X : Sq 29) := shift (gram X) 28
def H (X : Sq 29) (o : I) : Sq 29 :=
  Matrix.of fun i j => (A X i j-A X o i*A X o j)/4

structure Light (X : Sq 29) (o : I) : Prop where
  signs : Signs X
  normal : Normal X
  high : 2^28 * 315 * 7^12 ≤ X.det.natAbs
  short : ∀ T, DoublePanel.Panel X T → T.card ≤ 25
  rank : Overlap.rank29 X ≤ 3
  minimal : ∀ i, price X o ≤ price X i

namespace Light
variable {X : Sq 29} {o : I}
variable (l : Light X o)
include l

theorem budget : defect X ≤ 62 :=
  by
    have nz : X.det ≠ 0 := by
      intro e
      have h := l.high
      rw [e] at h
      exact absurd h (by decide)
    have h : ((2:ℝ)^28*315*7^12)^2 ≤ (X.det.natAbs:ℝ)^2 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast l.high) _
    have w := Energy.trimmed l.signs nz (m:=2) (k:=26) rfl (d:=28) (by decide) l.rank
      (a:=4303/200) (v:=6997/100) (by norm_num) (by norm_num) (by norm_num)
      (lt_of_lt_of_le (by norm_num) h)
    have e : ((gram X * gram X).trace:ℝ) < 26209 := by linarith only [w]
    have f : (gram X * gram X).trace < 26209 := by exact_mod_cast e
    rw [Energy.identity l.signs (by decide)] at f
    omega

theorem price_bound : 29*price X o ≤ 2*defect X := by
  have k : ∑ _ : I, price X o ≤ ∑ i, price X i :=
    Finset.sum_le_sum fun i _ => l.minimal i
  simpa only [total_cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] using k

theorem low : price X o ≤ 4 := by
  have := l.budget
  have := l.price_bound
  omega

theorem nonneg (i : I) : 0 ≤ edge X o i :=
  edge_nonneg l.signs (by decide) _ _

theorem diag (i : I) : A X i i = 1 := by
  norm_num [A,shift,gram_diag l.signs]

omit l in
theorem sym (X : Sq 29) (i j : I) : A X j i = A X i j := by
  have e : (gram X)ᵀ = gram X := by simp [gram]
  have u : gram X j i = gram X i j := congrArg (fun M : Sq 29 => M i j) e
  simp only [A,shift,Matrix.of_apply,u,eq_comm]

theorem residue (i j : I) : 4 ∣ A X i j - 1 := by
  by_cases ne : i = j
  · subst j;rw [l.diag,sub_self];exact dvd_zero _
  have u := gram_mod l.signs l.normal i j
  simp only [A,shift,Matrix.of_apply,ne,↓reduceIte,sub_zero]
  omega

theorem identity (i : I) : (A X o i)^2 = 1+8*edge X o i := by
  by_cases ne : o = i
  · subst i;simp [l.diag,edge]
  have u := formula (odd_entry l.signs (by decide) o i)
  simp only [A,shift,Matrix.of_apply,ne,↓reduceIte,sub_zero,edge]
  omega

theorem letter (i : I) : A X o i = 1 ∨ A X o i = -3 ∨ A X o i = 5 := by
  have h : edge X o i ≤ price X o := Finset.single_le_sum
    (f:=edge X o) (fun j _ => l.nonneg j) (Finset.mem_univ _)
  have m := l.identity i
  have n := l.residue o i
  have b := l.low
  have ub : A X o i ≤ 5 := by
    by_contra! a
    nlinarith only [h,m,b,show 6 ≤ A X o i by omega]
  have lb : -5 ≤ A X o i := by
    by_contra! a
    nlinarith only [h,m,b,show A X o i ≤ -6 by omega]
  omega

theorem recover (i j : I) : A X i j = A X o i*A X o j+4*H X o i j := by
  obtain ⟨a,ha⟩ := l.residue o i
  obtain ⟨b,hb⟩ := l.residue o j
  obtain ⟨c,hc⟩ := l.residue i j
  have d : (4:ℤ) ∣ A X i j-A X o i*A X o j := by
    refine ⟨c-a-b-4*a*b,?_⟩
    rw [sub_eq_iff_eq_add.mp ha,sub_eq_iff_eq_add.mp hb,sub_eq_iff_eq_add.mp hc]
    ring
  simp only [H,Matrix.of_apply,Int.mul_ediv_cancel' d]
  ring

theorem diagonal (i : I) : H X o i i = -2*edge X o i := by
  have m := l.recover i i
  rw [l.diag,← sq,l.identity] at m
  omega

omit l in
theorem reverse (X : Sq 29) (o i j : I) : H X o j i = H X o i j := by
  simp only [H,Matrix.of_apply,sym X i j,mul_comm]

theorem panel_price (T : SetN 29) (pl : DoublePanel.Panel X T) :
    (T.card:ℤ) * price X o ≤ defect X := by
  let v (i j : I) := if i ∈ T then edge X i j else 0
  have z (i j : I) : v i j + v j i ≤ edge X i j := by
    unfold v
    rw [edge_symm X j i]
    have h := edge_nonneg l.signs (by decide) i j
    by_cases a : i ∈ T
    · by_cases b : j ∈ T
      · have e : edge X i j = 0 := by
          by_cases u : i = j
          · simp [edge,u]
          have t := pl i a j b u
          have k := congrArg (fun z : ℤ => z^2) t
          simp only [sq_abs,one_pow] at k
          simp [edge,u,cost,k]
        simp [e]
      simp [a,b]
    simp [a];split <;> omega
  have k : (∑ i, ∑ j, (v i j + v j i)) ≤ ∑ i, price X i :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => z i j
  have e : (∑ i, ∑ j, v j i) = ∑ i, ∑ j, v i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib,e,total_cost] at k
  have t : (T.card:ℤ) * price X o ≤ ∑ i, ∑ j, v i j := by
    have m : (∑ i ∈ T, price X i) = ∑ i, ∑ j, v i j := by
      simp [v,price]
    rw [← m]
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=T) (fun i _ => l.minimal i)
  omega

theorem pay (v : V) (good : ∀ i, 0 ≤ v i)
    (plain : ∀ i j, v i = 0 → v j = 0 → A X i j = 1) : (if price X o < 3 then 4 else 9) ≤ ∑ i, v i := by
  let T := Finset.univ.filter (fun i => v i = 0)
  have panel : DoublePanel.Panel X T := by
    intro i hi j hj ne
    have e := plain i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    simpa [A,shift,ne] using congrArg (fun z : ℤ => |z|) e
  have h := l.short T panel
  have lower : (∑ i, if v i = 0 then (1:ℤ) else 0) = T.card := by
    rw [← Finset.sum_filter];simp [T]
  have k : (∑ _ : I, (1:ℤ)) ≤ ∑ i, ((if v i = 0 then (1:ℤ) else 0)+v i) :=
    Finset.sum_le_sum (fun i _ => by have := good i;split <;> omega)
  rw [Finset.sum_add_distrib,lower,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at k
  split
  · omega
  have t := l.panel_price T panel
  have b := l.budget
  have g := mul_le_mul_of_nonneg_left (show 3 ≤ price X o by omega)
    (show 0 ≤ (T.card:ℤ) by positivity)
  omega

theorem isotropic : ∃ i, H X o i i = 0 ∧ ∃ j, H X o i j ≠ 0 := by
  by_contra! no
  have h := l.pay (edge X o) l.nonneg (by
    intro i j hi hj
    have e (a : I) (ha : edge X o a = 0) : A X o a = 1 := by
      have b := l.identity a
      rcases l.letter a with t|t|t
      · exact t
      · rw [t,ha] at b;norm_num at b
      rw [t,ha] at b;norm_num at b
    rw [l.recover i j,e i hi,e j hj,no i (by rw [l.diagonal,hi,mul_zero]) j]
    norm_num)
  change (if price X o < 3 then 4 else 9) ≤ price X o at h
  have := l.low
  split at h <;> omega

end Light
end Trine

/-!
# The fourth-order minor and the resulting factorization
-/
namespace Trine
open Matrix Exact Fibre Finset Energy

set_option maxHeartbeats 1200000 in
private theorem expansion (p q a b u v w x y z h k : ℤ) :
    (!![1,1,q,b;1,1,q+4*v,b+4*x;p,p+4*u,p*q+4*y,p*b+4*z;
      a,a+4*w,a*q+4*h,a*b+4*k] : Sq 4).det =
      64*(v*z*w+u*h*x-w*x*y-u*v*k) := by
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [Fin.succAbove,Fin.succ]
  ring

structure Solution (X : Sq 29) (o : I) (x y : V) : Prop extends Light X o where
  equation : ∀ i j, A X i j = A X o i*A X o j+4*(x i*y j+y i*x j)

namespace Light
variable {X : Sq 29} {o : I}
variable (l : Light X o)
include l

set_option maxHeartbeats 1800000 in
theorem minor {i : I} (zero : H X o i i = 0) :
    relation (H X o) (H X o i) := by
  intro p q a b
  have hi : A X o i = 1 := by
    have z := l.recover i i
    rw [l.diag,zero] at z
    rcases l.letter i with u|u|u
    · exact u
    · rw [u] at z;norm_num at z
    rw [u] at z;norm_num at z
  let r : Fin 4 → I := ![o,i,p,a]
  let s : Fin 4 → I := ![o,i,q,b]
  have small : ((rat (A X)).submatrix r s).det = 0 := by
    by_contra nz
    have d := (rat (A X)).rank_submatrix_le r s
    rw [rank_of_det_ne_zero nz,Fintype.card_fin] at d
    exact (by decide : ¬ 4 ≤ 3) (d.trans l.rank)
  rw [← cast_minor,Int.cast_eq_zero] at small
  have e : (A X).submatrix r s =
      !![1,1,A X o q,A X o b;
         1,1,A X o q+4*H X o i q,A X o b+4*H X o i b;
         A X o p,A X o p+4*H X o i p,
         A X o p*A X o q+4*H X o p q,A X o p*A X o b+4*H X o p b;
         A X o a,A X o a+4*H X o i a,
         A X o a*A X o q+4*H X o a q,A X o a*A X o b+4*H X o a b] := by
    have f (j : I) : A X i j = A X o j + 4*H X o i j := by
      rw [l.recover i j,hi,one_mul]
    ext k t
    fin_cases k <;> fin_cases t
    · exact l.diag _
    · exact hi
    · rfl
    · rfl
    · exact (sym X o i).trans hi
    · exact l.diag _
    · exact f _
    · exact f _
    · exact sym X o p
    · exact (sym X i p).trans (f _)
    · exact l.recover _ _
    · exact l.recover _ _
    · exact sym X o a
    · exact (sym X i a).trans (f _)
    · exact l.recover _ _
    exact l.recover _ _
  rw [e,expansion] at small
  linarith only [small]

theorem solution : ∃ x y : V, Solution X o x y := by
  obtain ⟨i,zero,nonzero⟩ := l.isotropic
  obtain ⟨x,y,fac⟩ := split_form (H X o) (reverse X o)
    (fun j => ⟨-edge X o j,by rw [l.diagonal];ring⟩) nonzero (l.minor zero)
  exact ⟨x,y,l,fun i j => (l.recover i j).trans (by rw [fac])⟩

end Light
end Trine

/-!
# Integer rounding and panel inequalities for the moments
-/
namespace Trine
open Exact Matrix Finset Energy

private theorem scalar (x y r m : ℤ) (nonneg : 0 ≤ m)
    (sq : r^2 = 1+8*m) (odd : Odd r) (prod : x*y = -m) :
    |r*x| ≤ x*x+2*m ∧
    3*(|r*x|+|r*y|) ≤ 2*(x*x+y*y)+1+13*m := by
  obtain ⟨j,hj⟩ := odd
  have o : Odd |r| := by
    rcases le_total 0 r with h|h
    · exact ⟨j,by rw [abs_of_nonneg h,hj]⟩
    exact ⟨-j-1,by rw [abs_of_nonpos h];omega⟩
  obtain ⟨k,hk⟩ := o
  have absProd : |x| *|y| = m := by rw [← abs_mul,prod,abs_neg,abs_of_nonneg nonneg]
  have u : |x|^2 = x^2 := sq_abs _
  have v : |y|^2 = y^2 := sq_abs _
  have w : |r|^2 = r^2 := sq_abs _
  have one (z : ℤ) (nz : z ≠ 0) : 1 ≤ z^2 := by
    rcases lt_or_gt_of_ne nz with le|ge <;> nlinarith
  rw [abs_mul,abs_mul]
  constructor
  · have a := one (2*|x|-|r|) (by omega)
    nlinarith only [a,sq,u,w]
  have a := one (4*(|x|+|y|)-3*|r|) (by omega)
  nlinarith only [a,sq,u,v,w,absProd]

namespace Solution
variable {X : Sq 29} {o : I} {x y : V}
variable (c : Solution X o x y)
include c

theorem mirror : Solution X o y x := by
  refine ⟨c.toLight,fun i j => ?_⟩
  rw [c.equation i j,add_comm (x i*y j)]

theorem point (i : I) : x i*y i = -edge X o i := by
  have h := c.equation i i
  rw [c.diag,← sq,c.identity] at h
  linarith only [h]

theorem vertex (i : I) :
    |A X o i*x i| ≤ x i*x i+2*edge X o i ∧
    3*(|A X o i*x i|+|A X o i*y i|) ≤ 2*(x i*x i+y i*y i)+1+13*edge X o i := by
  obtain ⟨j,hj⟩ := c.residue o i
  exact scalar _ _ _ _ (c.nonneg i) (c.identity i) ⟨2*j,by omega⟩ (c.point i)

theorem support : (if price X o < 3 then 4 else 9) ≤ pairing x x := by
  apply c.pay (fun i => x i*x i) (fun _ => mul_self_nonneg _)
  intro i j hi hj
  have t (k : I) (hk : x k*x k = 0) : x k = 0 ∧ A X o k = 1 := by
    have h := eq_zero_of_mul_self_eq_zero hk
    have u := c.equation k k
    rw [c.diag,h] at u
    refine ⟨h,?_⟩
    rcases c.letter k with e|e|e
    · exact e
    · rw [e] at u;norm_num at u
    rw [e] at u;norm_num at u
  obtain ⟨xi,vi⟩ := t i hi
  obtain ⟨xj,vj⟩ := t j hj
  rw [c.equation,xi,xj,vi,vj]
  ring

theorem bound : |pairing (A X o) x| ≤ pairing x x + 2*price X o := by
  unfold pairing price
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (c.vertex i).1

theorem joint : 3*(|pairing (A X o) x|+|pairing (A X o) y|) ≤
    2*(pairing x x+pairing y y)+29+13*price X o := by
  have p := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (c.vertex i).2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at p
  unfold pairing price
  apply le_trans _ p
  exact mul_le_mul_of_nonneg_left (add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (Finset.abs_sum_le_sum_abs _ _)) (by decide)

theorem diagonal : pairing (A X o) (A X o) = 29+8*price X o := by
  simp only [pairing,← sq,c.identity,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one,price]

theorem negative : pairing x y = -price X o := by
  simp only [pairing,price,c.point,Finset.sum_neg_distrib]

end Solution
end Trine

/-!
# Determinant and trace from three columns

The dimensional factor in Sylvester's identity is obtained by the
same block factorization as in Six29.Compression. This time the
factorization need not have any repeated rows.
-/
namespace Trine
open Matrix Exact Fibre Energy Scalar
abbrev J := Fin 3

theorem sylvester (A : Matrix I J ℤ) (B : Matrix J I ℤ) :
    ((28:ℤ) • (1 : Sq 29) + A * B).det =
      28^26 * ((28:ℤ) • (1 : Sq 3) + B * A).det := by
  let U := (28:ℤ) • (1 : Sq 29)
  let V := (28:ℤ) • (1 : Sq 3)
  have eq :
      fromBlocks U 0 0 (1 : Sq 3) * fromBlocks 1 (-A) B V =
      fromBlocks U (-A) B 1 * fromBlocks (1 : Sq 29) 0 0 V := by
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_one,Matrix.one_mul,
      zero_add,add_zero,smul_zero,U,V,Matrix.smul_mul,Matrix.mul_smul]
  have h := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_one₁₁,Matrix.det_fromBlocks_one₂₂,Matrix.mul_neg,Matrix.neg_mul,
    sub_neg_eq_add,sub_neg_eq_add,det_one,det_one,mul_one,one_mul] at h
  have u : U.det = 28^29 := by unfold U; rw [det_smul,det_one,mul_one,Fintype.card_fin]
  have v : V.det = 28^3 := by unfold V; rw [det_smul,det_one,mul_one,Fintype.card_fin]
  rw [u,v] at h
  change (U + A * B).det = 28^26 * (V + B * A).det
  linarith only [h]

def L (r x y : V) : Matrix I J ℤ := Matrix.of fun i => ![r i,x i,y i]
def K (r x y : V) : Matrix J I ℤ := Matrix.of fun a i => ![r i,4*y i,4*x i] a

def compressed (d a b s t : ℤ) : Sq 3 :=
  !![29+8*d,s,t;4*t,-4*d,4*b;4*s,4*a,-4*d]

theorem small_det (d a b s t : ℤ) :
    ((28:ℤ) • (1 : Sq 3) + compressed d a b s t).det = 16*volume d a b s t := by
  simp only [Matrix.det_fin_three,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  simp [compressed,volume]
  ring

theorem small_trace (d a b s t : ℤ) :
    (compressed d a b s t * compressed d a b s t).trace = 841+16*energy d a b s t := by
  simp [compressed,Matrix.trace,Fin.sum_univ_three,energy]
  ring

private theorem swap (x y : V) : pairing x y = pairing y x := by
  simp only [pairing,mul_comm]

theorem bilinear (r x y : V) (d : ℤ)
    (h : pairing r r = 29+8*d) (e : pairing x y = -d) :
    K r x y * L r x y = compressed d (pairing x x) (pairing y y)
      (pairing r x) (pairing r y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K,L,compressed,Matrix.mul_apply,mul_assoc,← Finset.mul_sum]
  · exact h
  · rfl
  · rfl
  · rw [← show pairing y r = ∑ i, y i*r i from rfl,swap y r]
  · rw [← show pairing y x = ∑ i, y i*x i from rfl,swap y x,e];ring
  · rfl
  · rw [← show pairing x r = ∑ i, x i*r i from rfl,swap x r]
  · rfl
  · rw [← show pairing x y = ∑ i, x i*y i from rfl,e];ring

namespace Solution
variable {X : Sq 29} {o : I} {x y : V}
variable (c : Solution X o x y)
include c

theorem decompose :
    gram X = (28:ℤ) • (1 : Sq 29) + L (A X o) x y * K (A X o) x y := by
  ext i j
  have e := c.equation i j
  change gram X i j - (if i=j then 28 else 0) =
    A X o i*A X o j + 4*(x i*y j+y i*x j) at e
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases q : i = j <;>
    simp [Matrix.mul_apply,L,K,Fin.sum_univ_three,q] at e ⊢ <;>
    linarith only [e]

theorem value :
    target (volume (price X o) (pairing x x) (pairing y y)
      (pairing (A X o) x) (pairing (A X o) y)) := by
  have d : (gram X).det = (X.det.natAbs:ℤ)^2 := by
    rw [Int.natCast_natAbs,sq_abs,gram_det]
  rw [c.decompose,sylvester,bilinear _ x y _ c.diagonal c.negative,small_det] at d
  unfold target
  obtain ⟨k,h⟩ := Overlap.rank_four c.signs (c.rank.trans (by decide))
  have a := c.high
  have b := Upper29.strict X c.signs
  have r : 45 ≤ k ∧ k ≤ 48 := by omega
  rw [h] at d
  obtain ⟨lo,hi⟩ := r
  interval_cases k <;> norm_num at d <;> omega

set_option maxHeartbeats 1200000 in
theorem cost :
    energy (price X o) (pairing x x) (pairing y y)
      (pairing (A X o) x) (pairing (A X o) y) = defect X := by
  have d := Energy.identity c.signs (by decide)
  let U := L (A X o) x y
  let W := K (A X o) x y
  have cross : (U*W).trace = 29 := by
    rw [Matrix.trace_mul_comm]
    unfold U W
    rw [bilinear _ x y _ c.diagonal c.negative]
    simp [Matrix.trace,Fin.sum_univ_three,compressed];ring
  have h : (U*W*(U*W)).trace = (W*U*(W*U)).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  unfold U W at h
  rw [bilinear _ x y _ c.diagonal c.negative,small_trace] at h
  rw [c.decompose] at d
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,
    Fintype.card_fin] at d
  unfold U W at cross
  rw [h,cross] at d
  norm_num at d
  linarith only [d]

theorem impossible : False := by
  have e := c.cost
  have p := c.support
  have q := c.mirror.support
  have low : price X o ≤ 2 := by
    by_contra! high
    have z := c.low
    rw [ite_eq_right (by omega : ¬price X o < 3)] at p q
    have h := mul_le_mul c.bound c.mirror.bound (abs_nonneg _)
      ((abs_nonneg _).trans c.bound)
    rw [← abs_mul,abs_le] at h
    have m := mul_nonneg
      (show 0 ≤ pairing x x - 2*price X o by omega)
      (show 0 ≤ pairing y y - 2*price X o by omega)
    have b : energy (price X o) (pairing x x) (pairing y y)
        (pairing (A X o) x) (pairing (A X o) y) ≤ 62 := by rw [e];exact c.budget
    unfold energy at b
    have v : 29*price X o - 2*price X o*price X o ≤ 62 := by
      linarith only [m,h.1,b]
    have t : price X o = 3 ∨ price X o = 4 := by omega
    rcases t with t|t <;> rw [t] at v <;> norm_num at v
  rw [ite_eq_left (by omega : price X o < 3)] at p q
  have v : Feasible (price X o) (pairing x x) (pairing y y)
      (pairing (A X o) x) (pairing (A X o) y) :=
    ⟨Finset.sum_nonneg (fun i _ => c.nonneg i),low,p,q,
      c.bound,c.mirror.bound,c.joint,by rw [e];exact c.price_bound,by rw [e];exact c.budget,c.value⟩
  exact v.fail

end Solution

theorem panel {X : Sq 29} (s : Signs X) (n : Normal X)
    (high : 2^28 * 315 * 7^12 ≤ X.det.natAbs) (r : Overlap.rank29 X ≤ 3) :
    ∃ T : SetN 29, 26 ≤ T.card ∧ DoublePanel.Panel X T := by
  by_contra! fail
  obtain ⟨o,_,m⟩ := Finset.univ.exists_min_image (price X) Finset.univ_nonempty
  have f : Light X o := ⟨s,n,high,fun T v => by
    by_contra! k
    exact fail T (by omega) v,r,fun i => m i (Finset.mem_univ _)⟩
  obtain ⟨_,_,c⟩ := f.solution
  exact c.impossible

theorem four {X : Sq 29} (s : Signs X) (n : Normal X)
    (high : 1188957517256767569920 ≤ X.det.natAbs) :
    4 ≤ Overlap.rank29 X := by
  by_contra! small
  obtain ⟨T,big,pl⟩ := panel s n (by omega) (by omega)
  have := Panel26.at_most s high (Or.inl pl)
  omega

#check panel
#check four
#print axioms panel
#print axioms four
end Trine
