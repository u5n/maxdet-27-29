import Cover.Kernel

/-!
# Sparse rank witnesses for arbitrary prefix sizes

A marked row set is proposed by a bit mask. Identical sparse columns
give an upper bound on the restricted rank. Integer linear functionals
which separate successive columns give a lower bound on the large rank.
-/
namespace Global29
open Upper29

structure Mark where
  point : Nat
  pick : Nat
  k : Nat
  bits : Nat

namespace Mark

def group (m : Mark) (r : Nat) :=
  (List.range r).filter (fun j => m.pick.testBit j)

def code (m : Mark) (r i : Nat) := m.bits >>> ((5+5*r)*i)

def index (m : Mark) (r i : Nat) := (m.code r i) &&& 31

def func (m : Mark) (r i a : Nat) : Int :=
  if a < r then ((((m.code r i) >>> (5+5*a)) &&& 31 : Nat) : Int)-16 else 0

def works (m : Mark) (g : Raw) (r : Nat) : Bool :=
  every m.k fun i =>
    let u := m.func r i
    let j := m.index r i
    decide (j < r ∧ applySparse u (g.col j) ≠ 0) &&
    every i (fun t => applySparse u (g.col (m.index r t)) == 0)

def grade (f t k : Nat) : Int := 28*(2*(f:Int)-2*t+k+1-29)-(f:Int)^2

def check (m : Mark) (g : Raw) (r : Nat) : Bool :=
  let f := (m.group r).length
  let t := ((m.group r).map g.col).eraseDups.length
  decide (m.point < r ∧ 1 < f ∧ f < 27 ∧ -1 ≤ grade f t m.k) &&
    (g.col m.point == []) && m.works g r

end Mark
end Global29
