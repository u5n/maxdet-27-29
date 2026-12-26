import Std

/-!
# Order 27, exact generation from an empty triangle

An entry of a block is an unscaled integer inner product. The arrays in
a frame give the *ordinary* determinant and adjugate, not their normalized
counterparts in the reference enumeration. Each extension uses the full
greedy-deletion test. The search cutoff includes equality at Tamura's value.
-/
namespace Global27

abbrev Vec := Nat → Int
abbrev Rows := Array (Array Int)
abbrev Block := List (List Int)

def rows (r : Nat) (f : Nat → Nat → Int) : Rows :=
  ((List.range r).map fun i => ((List.range r).map (f i)).toArray).toArray

def cell (g : Block) (i j : Nat) := ((g[i]?.getD [])[j]?).getD 0

def entry (a : Rows) (i j : Nat) := ((a[i]?.getD #[])[j]?).getD 0

def array (r : Nat) (f : Vec) := ((List.range r).map f).toArray

def fetch (a : Array Int) (i : Nat) := a[i]?.getD 0

def block (r : Nat) (f : Nat → Nat → Int) : Block :=
  (List.range r).map fun i => (List.range r).map (f i)

def tab (x : Vec) (i : Nat) (a : Int) : Vec :=
  fun j => if j = i then a else x j

def attach (a : Nat → Nat → Int) (r : Nat) (v : Vec) (y : Int) (i j : Nat) :=
  if i = r then (if j = r then y else v j)
  else if j = r then v i else a i j

def new (g : Block) (r : Nat) (x : Vec) :=
  block (r+1) (attach (cell g) r x 27)

def total (f : Vec) : Nat → Int
  | 0 => 0
  | r+1 => total f r + f r

def all (r : Nat) (f : Nat → Bool) := (List.range r).all f

def chart (g : Block) (j : Nat) : Vec := fun i => cell g i j

structure Line where
  den : Int
  num : Int
  cross : Array Int
  deriving Inhabited

structure Frame where
  det : Int
  adj : Rows
  lines : Array Line

def Frame.empty : Frame := ⟨1,#[],#[]⟩

def Frame.row (f : Frame) (i : Nat) := f.lines[i]?.getD default

def Frame.image (f : Frame) (r : Nat) (v : Vec) (i : Nat) :=
  total (fun j => entry f.adj i j * v j) r

def Frame.push (f : Frame) (r : Nat) (v : Vec) : Frame :=
  let u := array r (f.image r v)
  let e := 27*f.det - total (fun i => v i * fetch u i) r
  let q := fun i j => (e * entry f.adj i j + fetch u i * fetch u j)/f.det
  ⟨e,rows (r+1) (attach q r (fun i => -(fetch u i)) f.det),
    f.lines.push ⟨f.det,e,u⟩⟩

def setup (g : Block) : Nat → Frame
  | 0 => Frame.empty
  | r+1 => (setup g r).push r (chart g r)

/-- A bordering determinant over the prefix of length i+1. -/
def Line.step (w : Line) (i : Nat) (x : Vec) (e : Int) :=
  let z := w.den * x i - total (fun k => fetch w.cross k * x k) i
  (w.num*e - z^2)/w.den

/-- Every old deletion must have determinant at most f.det. -/
def Frame.top (f : Frame) (r : Nat) (x : Vec) (e : Int) :=
  all r fun i =>
    decide (entry f.adj i i * e + (f.image r x i)^2 ≤ f.det^2)

def exceptional (z : Int) := z == -5 || z == 7

def used (g : Block) (r : Nat) :=
  (List.range r).any fun i => (List.range i).any fun j => exceptional (cell g i j)

/-- A transposition test, also valid for nonadjacent interchangeable rows. -/
def interchangeable (g : Block) (r i j : Nat) :=
  all r fun k => i==k || j==k || cell g i k == cell g j k

def digits (busy : Bool) : List Int := if busy then [-1,3] else [-1,3,-5,7]

def cut : Int := (13293406466724593664-1)^2

end Global27
