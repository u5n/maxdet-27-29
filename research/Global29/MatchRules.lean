import Global29.NormSearch
import Global29.Separation

/-!
# Column types for a matching of twelve negative edges

A type records the number k of agreeing pairs, the sum t of the signs
on agreeing pairs, and the sum h on the other three rows. The latter
is positive after arbitrary column sign changes.
-/
namespace Global29.Matching
open Global29.Complement Separation

structure Point where
  k : ℤ
  t : ℤ
  h : ℤ
  deriving DecidableEq

namespace Point

def scale (x : Point) := 7*x.t+3*x.h

def norm (x : Point) := 8496-1239*x.k+4*(x.scale*x.scale)

def points (k a : ℕ) : List Point :=
  [⟨k,2*(a:ℤ)-k,1⟩,⟨k,2*(a:ℤ)-k,3⟩]

def candidates : List Point :=
  ((List.range 13).flatMap (fun k => (List.range (k+1)).flatMap (points k))).filter
    (fun x => decide (0 ≤ x.norm))

theorem in_candidates {x : Point} (hk : 0 ≤ x.k) (ku : x.k ≤ 12)
    (lo : -x.k ≤ x.t) (hi : x.t ≤ x.k) (par : 2 ∣ x.t+x.k) (h : x.h=1 ∨ x.h=3)
    (nn : 0 ≤ x.norm) : x ∈ candidates := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨x.k.toNat,List.mem_range.mpr (by omega),?_⟩,
    decide_eq_true nn⟩
  refine List.mem_flatMap.mpr ⟨((x.t+x.k)/2).toNat,List.mem_range.mpr (by omega),?_⟩
  have a : 2*(↑((x.t+x.k)/2).toNat:ℤ)-x.k=x.t := by omega
  simp only [points,a,Int.toNat_of_nonneg hk]
  rcases h with h|h
  · rw [← h];exact List.mem_cons_self
  rw [← h];exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Residue and modulus of the off-diagonal entry. -/
def refinePair (x y : Point) (r : ℤ) : ℤ × ℤ :=
  if x.k=0 ∨ y.k=0 then (7434,r-3717*(12-x.k-y.k))
  else if x.k=12 ∨ y.k=12 then (9912,r-4956*(x.k+y.k-12))
  else (1239,r)

def check (x y : Point) (s : ℤ) : Bool :=
  let u := refinePair x y (4*x.scale*y.scale-2124*s)
  normTest x.norm y.norm 59 u.1 u.2

def pair (x y : Point) : Bool :=
  if x.h=3 then if y.h=3 then check x y 3 else check x y 1
  else if y.h=3 then check x y 1 else check x y 3 || check x y (-1)

end Point

structure Weight where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def cost (w : Weight) (x : Point) :=
  w.a+w.b*x.k+w.c*(x.t*x.t)+w.d*(x.h*x.h)+w.e*(x.t*x.h)

def total (w : Weight) := 29*w.a+156*w.b+288*w.c+93*w.d+36*w.e

def rules : Rules Point Weight := ⟨Point.pair,cost,total⟩

end Global29.Matching
