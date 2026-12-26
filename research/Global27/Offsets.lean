import Global27.Unsigned
import Global27.Projection

/-! # Recovering signed row products from nonnegative shifts -/
namespace Global27.Packed.Box
open Archive27 (lane ones spread)
open Finset (sum_range_succ mem_range)

def mag (n m : ℕ) := (n-m)+(m-n)
def off (p : Box) (i : ℕ) := i*p.r+(p.r-1)
def bias0 (p : Box) := 32*p.r*p.center
def bp (p : Box) := p.big*ones p.w p.r
def quota (p : Box) (i : ℕ) := 32*lane p.w p.bp (p.off i)
def cost0 (p : Box) (i : ℕ) := (p.d i).toNat
def blockAt (p : Box) (i : ℕ) := lane (p.w*p.r) p.big i

variable {p : Box} {i j : ℕ} {f : ℕ → ℕ}

theorem rawRange (h : p.ready=true) (j) (hj : j < p.size) :
    lane p.w p.big j ≤ 2*p.center := by
  have m := (range (rules h).1.1).2.2 j hj
  rw [digit,abs_le] at m
  omega

theorem rawBound (h : p.ready=true) : p.r*(2*p.center*39) < 2^p.w := by
  have l := Nat.mul_le_mul_right (2*p.center*39) (range (rules h).1.1).1
  rw [twice p.width,p.padding]
  have := p.positive
  omega

theorem rawProduct (h : p.ready=true) (hr : 0 < p.r) (hi : i < p.count)
    (cap : ∀ j < p.r, f j ≤ 39) :
    (lane p.w (p.big*spread p.w f p.r) (p.off i):ℤ) =
      ∑ j : Fin p.r, (p.readAt i j+(p.center:ℤ))*f j := by
  have eq : spread p.w (lane p.w p.big) (p.count*p.r) = p.big := by
    rw [spread_lane];exact Nat.mod_eq_of_lt (range (rules h).1.1).2.1
  have step := unsigned_row hi hr (rawBound h) (rawRange h) cap
  rw [eq] at step
  refine step.trans ?_
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [dite_eq_left (mem_range.mp hj)]
  simp [readAt,digit]

theorem rawShort (h : p.ready=true) (hr : 0 < p.r) (hi : i < p.count)
    (cap : ∀ j < p.r, f j ≤ 39) :
    lane p.w (p.blockAt i * spread p.w f p.r) (p.r-1) =
      lane p.w (p.big * spread p.w f p.r) (p.off i) := by
  have cap' (j) (hj : j < 1*p.r) : lane p.w (p.blockAt i) j ≤ 2*p.center := by
    rw [one_mul] at hj
    rw [blockAt,Archive27.lane_nested hj]
    have b : i*p.r+p.r ≤ p.size := by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right p.r hi
    exact rawRange h _ (by omega)
  have step := unsigned_row (show 0<1 by decide) hr (rawBound h) cap' cap
  rw [one_mul,spread_lane,Nat.mod_eq_of_lt (show p.blockAt i < 2^(p.w*p.r) from Archive27.lane_lt _ _ _),
    zero_mul,zero_add] at step
  apply Int.ofNat_inj.mp
  rw [step,rawProduct h hr hi cap,Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [dite_eq_left (mem_range.mp hj),zero_add,blockAt,
    Archive27.lane_nested (by omega : p.r-1-j<p.r)]
  simp [readAt,digit]

theorem rawQuota (h : p.ready=true) (hr : 0 < p.r) (hi : i < p.count) :
    (p.quota i:ℤ) = ∑ j : Fin p.r, (32:ℤ)*(p.readAt i j+p.center) := by
  rw [quota,bp,repeat_one p.width,Nat.cast_mul,rawProduct h hr hi (by simp),Finset.mul_sum]
  simp

def weight (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, f k

theorem rawEvaluation (h : p.ready=true) (hr : 0 < p.r) (hi : i < p.count)
    (cap : ∀ j < p.r, f j ≤ 39) :
    (↑(lane p.w (p.big * spread p.w f p.r) (p.off i) + p.bias0):ℤ) -
      ↑(p.quota i + p.center * weight f p.r) =
      ∑ j : Fin p.r, p.readAt i j * ((f j:ℤ)-32) := by
  have extend : (p.bias0:ℤ) = ∑ _ : Fin p.r, (32:ℤ)*p.center := by simp [bias0];ring
  have mass : ((weight f p.r:ℕ):ℤ) = ∑ j : Fin p.r, (f j:ℤ) := by
    rw [weight,←Fin.sum_univ_eq_sum_range]
    push_cast
    rfl
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,rawProduct h hr hi cap,
    rawQuota h hr hi,extend,mass,Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mag_sq (a b : ℕ) : ((mag a b * mag a b:ℕ):ℤ) = ((a:ℤ)-b)^2 := by
  have e : (mag a b:ℤ) = |(a:ℤ)-b| := by unfold mag;rw [abs_eq_max_neg];omega
  rw [Nat.cast_mul,e,←sq,sq_abs]

end Global27.Packed.Box
