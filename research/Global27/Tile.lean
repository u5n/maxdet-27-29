import Global27.Digits
import Exact.Pair

/-! # Twenty-seven dot products in parallel

A row of the small matrix uses six bits per entry with an offset of 32.
The other matrix is encoded by reversed rows, with high bits reserved
for signed products. The check of all input widths precedes every
application of the convolution identity.
-/
namespace Global27.Packed
open Archive27 (lane spread ones)
open Exact Matrix

structure Tile where
  h : ℕ
  big : ℕ
  small : ℕ

namespace Tile

def w (t : Tile) := t.h + 12
def center (t : Tile) := 1 <<< t.h

def row (t : Tile) (i : ℕ) := lane (6*27) t.small i

def entry (t : Tile) (i j : ℕ) := (lane 6 (t.row i) j:ℤ)-32

def wide (t : Tile) (i : ℕ) : ℤ :=
  (spread t.w (lane 6 (t.row i)) 27 : ℤ) - (ones t.w 27:ℤ)*32

def flat (t : Tile) : ℤ := (t.big:ℤ) - (ones t.w (27*27):ℤ)*t.center

def digit (t : Tile) (k : ℕ) : ℤ := (lane t.w t.big k:ℤ)-t.center

def T (t : Tile) : Sq 27 := Matrix.of fun i j => t.digit (i.val*27+(26-j.val))
def G (t : Tile) : Sq 27 := Matrix.of fun i j => t.entry i j

def fits (t : Tile) := thin t.w (27*27) t.big (2*t.center-1)

def product (t : Tile) (j : ℕ) := padded t.w (27*27+27) (t.flat*t.wide j)
def val (t : Tile) (i j : ℕ) := balanced t.w (t.product j) (i*27+26)

variable (t : Tile)

theorem width : 0 < t.w := by unfold w;omega

theorem positive : 0 < t.center := by rw [center,Nat.shiftLeft_eq,one_mul];exact Nat.two_pow_pos _

theorem padding : bias t.w = t.center * 2048 := by
  rw [bias,center,w,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
    show t.h+12-1=t.h+11 by omega,pow_add]
  rfl

theorem space : 2*t.center < 2^t.w := by
  rw [twice t.width,t.padding]
  have := t.positive
  omega

theorem wide_poly (j : ℕ) : t.wide j = poly t.w 27 (t.entry j) := by
  rw [wide,spread_poly,ones_poly t.width,poly,poly,poly,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

theorem entries (j k : ℕ) : |t.entry j k| ≤ 32 := by
  have h : lane 6 (t.row j) k < 64 := Archive27.lane_lt _ _ _
  rw [entry,abs_le]
  omega

variable {t}

theorem size (ok : t.fits = true) :
    t.big < 2^(t.w*(27*27)) ∧ ∀ i < 27*27, |t.digit i| ≤ (t.center:ℤ) := by
  obtain ⟨len,bound⟩ := thin_spec t.width (show 2*t.center-1 < 2^t.w by
    have := t.space;omega) ok
  refine ⟨len,fun i hi => ?_⟩
  rw [digit,abs_le]
  have := t.positive
  have := bound i hi
  omega

theorem flat_poly (ok : t.fits = true) : t.flat = poly t.w (27*27) t.digit :=
  signed_poly t.width (size ok).1 _

theorem dot (ok : t.fits = true) (i j : Fin 27) :
    t.val i j = (t.T * t.Gᵀ) i j := by
  have bound : (27:ℤ)*(t.center*32) < (bias t.w:ℤ) := by
    rw [t.padding]
    have := t.positive
    omega
  rw [val,product,t.wide_poly,flat_poly ok]
  rw [read_row t.width i.isLt (by positivity) (by decide) bound
    (size ok).2 (fun k _ => t.entries j k) (by decide),Matrix.mul_apply,
    Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [dite_eq_left (Finset.mem_range.mp hk)]
  rfl

end Tile
end Global27.Packed
