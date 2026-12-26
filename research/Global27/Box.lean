import Global27.Digits
import Global27.Frame

/-! # A packed frame certificate for any principal order up to 25

One word holds an (r+r)-by-r array, read in reverse row order within
each row. The first r rows give triangular bordering vectors and the
other r rows claim to be the adjugate. The small r-by-r panel uses
forward six-bit lanes. The witness uses no untrusted arithmetic oracle.
-/
namespace Global27.Packed
open Exact Matrix
open Archive27 (lane ones spread)

structure Box where
  r : ℕ
  h : ℕ
  big : ℕ
  small : ℕ
  det : ℤ

namespace Box

def w (p : Box) := p.h + 12
def count (p : Box) := p.r + p.r
def center (p : Box) := 1 <<< p.h
def size (p : Box) := p.count*p.r
def row (p : Box) (j : ℕ) := lane (6*p.r) p.small j
def v (x j : ℕ) := (lane 6 x j:ℤ) - 32
def col (p : Box) (j i : ℕ) := v (p.row j) i
def g (p : Box) : Block := block p.r p.col
def wide (p : Box) (x : ℕ) : ℤ :=
  (spread p.w (lane 6 x) p.r:ℤ) - (ones p.w p.r:ℤ)*32

def line (p : Box) (x : ℕ) : ℤ :=
  (x:ℤ) - (ones p.w p.size:ℤ)*p.center
def digit (p : Box) (k : ℕ) : ℤ := (lane p.w p.big k:ℤ)-p.center
def readAt (p : Box) (i j : ℕ) : ℤ := p.digit (i*p.r+(p.r-1-j))

def fits (p : Box) := decide (p.r ≤ 25) && thin p.w p.size p.big (2*p.center-1)

def prod (p : Box) (x : ℤ) := padded p.w (p.size+p.r) (p.line p.big*x)
def atRow (p : Box) (a i : ℕ) := balanced p.w a (i*p.r+(p.r-1))

variable (p : Box)

theorem width : 0 < p.w := by unfold w;omega

theorem positive : 0 < p.center := by
  rw [center,Nat.shiftLeft_eq,one_mul]
  exact Nat.two_pow_pos _

theorem padding : bias p.w = p.center * 2048 := by
  rw [bias,center,w,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    show p.h+12-1=p.h+11 by omega,pow_add]
  rfl

theorem space : 2*p.center < 2^p.w := by
  rw [twice p.width,p.padding]
  have := p.positive
  omega

theorem wide_poly (x) : p.wide x = poly p.w p.r (v x) := by
  rw [wide,spread_poly,ones_poly p.width,poly,poly,poly,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

theorem entries (x k) : |v x k| ≤ 32 := by
  have h : lane 6 x k < 64 := Archive27.lane_lt _ _ _
  rw [v,abs_le]
  omega

theorem get {i j} (hi : i < p.r) (hj : j < p.r) :
    cell p.g i j = p.col i j := cell_block _ hi hj

variable {p}

theorem range (ok : p.fits = true) : p.r ≤ 25 ∧ p.big < 2^(p.w*p.size) ∧
    ∀ i < p.size, |p.digit i| ≤ (p.center:ℤ) := by
  rw [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨len,bound⟩ := thin_spec p.width (show 2*p.center-1 < 2^p.w by
    have := p.space;omega) ok.2
  refine ⟨ok.1,len,fun i hi => ?_⟩
  rw [digit,abs_le]
  have := p.positive
  have := bound i hi
  omega

theorem flat_poly (ok : p.fits = true) : p.line p.big = poly p.w p.size p.digit :=
  signed_poly p.width (range ok).2.1 _

theorem padding_bound (ok : p.fits = true) : (p.r:ℤ)*(p.center*32) < (bias p.w:ℤ) := by
  have le : (p.r:ℤ) ≤ 25 := by exact_mod_cast (range ok).1
  rw [p.padding,Nat.cast_mul,Nat.cast_ofNat]
  have := p.positive
  linarith only [mul_le_mul_of_nonneg_right le (show (0:ℤ) ≤ p.center*32 by positivity),
    show (0:ℤ)<p.center by exact_mod_cast this]

theorem dot (ok : p.fits = true) (hr : 0 < p.r) {i : ℕ} (hi : i < p.count)
    {x : ℤ} {f : Vec} (eq : x = poly p.w p.r f) (small : ∀ j < p.r, |f j| ≤ 32) :
    p.atRow (p.prod x) i = ∑ j : Fin p.r, p.readAt i j * f j := by
  rw [atRow,prod,eq,flat_poly ok,size,read_row p.width hi (by positivity) (by decide)
    (padding_bound ok) (range ok).2.2 small hr,Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [dite_eq_left (Finset.mem_range.mp hj)]
  rfl

theorem matrix (ok : p.fits = true) (j : Fin p.r) {i : ℕ} (hi : i < p.count) :
    p.atRow (p.prod (p.wide (p.row j))) i =
      ∑ k : Fin p.r, p.readAt i k * cell p.g j k := by
  rw [dot ok (Nat.zero_lt_of_lt j.isLt) hi (p.wide_poly _) (fun k _ => entries _ k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [p.get j.isLt k.isLt]
  rfl

end Box
end Global27.Packed
