import Archive27.Kernel

/-!
# Independent order-29 checks

Use a variable diagonal shift d.  Each certificate checks
d C + B L C = t B for G = dI + U B Uᵀ, with expected C-energy (29-d)t.
The packed score evaluator and guarded masks come from Archive27.Kernel.
-/

namespace Archive29

open Archive27 (Shape ZM ZV each total signed count polynomial nonzero multiple31 keep ones)

structure Row where
  index : Nat
  root : Nat
  second : Nat
  rest : Shape
  labels : Nat
  blocks : Nat
  shift : Nat
  t : Nat
  cw : Nat
  inverse : Nat
  kind : Nat
  dual : Nat
  r : Nat
  w : Nat
  split : Bool

namespace Row

/-- Reuse the dimension-free signed-column representation. No order-27
    check on this record is required or invoked. -/
def descriptor (a : Row) : Archive27.Row :=
  ⟨a.index,a.root,a.second::a.rest,a.labels,0,a.t,a.cw,a.inverse,
    a.kind,a.dual,a.r,a.w⟩

abbrev shape (a : Row) := a.descriptor.shape
abbrev m (a : Row) := a.descriptor.m
abbrev size (a : Row) := a.descriptor.size
abbrev group (a : Row) := a.descriptor.group
abbrev C (a : Row) := a.descriptor.C
abbrev D (a : Row) := a.descriptor.D

def B (a : Row) : ZM := fun i j => signed 5 a.blocks (a.m*i+j)

def groupsOK (a : Row) : Bool :=
  each (fun i => decide (total (fun u => if a.group u = i then 1 else 0) 29 = a.size i)) a.m

def inverseOK (a : Row) : Bool :=
  each (fun i => each (fun j =>
    decide ((a.shift:Int)*a.C i j + total (fun h => a.B i h * a.size h * a.C h j) a.m =
       (a.t : Int) * a.B i j)) a.m) a.m

def moment (a : Row) (i j : Nat) : Int :=
  (if i = j then (a.shift:Int) * a.size i else 0) + a.size i * a.size j * a.B i j

def target (a : Row) : Int :=
  total (fun i => total (fun j => a.D i j * a.moment i j) a.m) a.m

/-- Optionally freeze the second coordinate to keep peak memory bounded. -/
def tiles (a : Row) : Nat := if a.split then a.second + 1 else 1

def tile (a : Row) : Shape := 0 :: (if a.split then 0 else a.second) :: a.rest

def offset (j i : Nat) : Nat := if i = 1 then j else 0

def origin (a : Row) (j : Nat) : ZV :=
  fun i => a.size i - 2*(offset j i : Int)

def goal (a : Row) : Int := (29-(a.shift:Int))*(a.t:Int)

def Q (a : Row) (j : Nat) :=
  polynomial a.w a.tile (a.origin j) (1 <<< a.r) a.C a.goal

def keepP (a : Row) (j : Nat) :=
  keep a.w (count a.tile) a.r (a.Q j) (polynomial a.w a.tile (a.origin j) 31 a.D 0)

def test (a : Row) (j : Nat) : Bool :=
  if a.kind = 0 then
    decide (nonzero a.w (count a.tile) a.r (a.Q j) = ones a.w (count a.tile))
  else multiple31 a.w (count a.tile) (a.keepP j)

def basic (a : Row) : Bool :=
  decide (0 < a.shift) && decide (0 < a.t) &&
  decide (15 ≤ a.w) && decide (a.r + 10 ≤ a.w) &&
  decide (a.tile.sum ≤ 29) && a.groupsOK && a.inverseOK &&
  decide (a.kind = 0 ∨ a.target % 31 ≠ 0)

def ok (a : Row) : Bool := a.basic && each a.test a.tiles

theorem tileSucc (a : Row) (k : Nat) (h : each a.test k = true)
    (u : a.test k = true) : each a.test (k+1) = true := by
  simp only [each,h,u,Bool.and_true]

end Row

abbrev Checked := { a : Row // a.ok = true }

end Archive29
