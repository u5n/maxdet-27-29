import Global27.Code

/-! # The executable search and all pruning rules

The normalizer computes an arbitrary simultaneous permutation by sorting
colours. Only the array after reordering serves
as a key. No claim about canonical graph labelling is needed.
-/
namespace Global27

structure Gate where
  a : Int
  b : Int
  m : Nat

def Gate.test (q : Gate) (e : Int) := decide (q.b < q.a * e^q.m)

/-- Newton's iteration is a hint. We verify the test at the returned
integer and allow a weaker lower bound. -/
def Gate.hint (q : Gate) (upper : Int) : Nat → Int
  | 0 => upper
  | fuel+1 =>
    let x := q.hint upper fuel
    ((q.m-1 : Nat)*x + q.b / (q.a * x^(q.m-1))) / q.m

def Gate.floor (q : Gate) (d : Int) :=
  let k := q.hint (27*d) 9
  if 0 ≤ k ∧ q.a * k^q.m ≤ q.b then k else 0

def primary (r : Nat) (d : Int) : Gate :=
  ⟨1,cut * d^(26-r),27-r⟩

def secondary (d e : Int) : Gate := ⟨e,cut*d,1⟩

structure Choice where
  x : Vec
  val : Int
  busy : Bool

def caps (g : Block) (r : Nat) (fixed : Vec) (i : Nat) :=
  (List.range i).filter (fun k => fixed k == fixed i && interchangeable g r k i)

def can (g : Block) (r : Nat) (fixed : Vec) (i : Nat) (x : Vec) (t : Int) :=
  (caps g r fixed i).all (fun k => decide (t ≤ x k))

def walk (f : Frame) (g : Block) (r : Nat) (q : Gate) (lo : Int) (fixed : Vec) :
    Nat → Nat → Bool → Vec → Int → List Choice
  | 0, _, busy, x, e =>
    if q.test e && f.top r x e then [⟨x,e,busy⟩] else []
  | fuel+1, i, busy, x, e =>
    (digits busy).flatMap fun t =>
      if can g r fixed i x t then
        let y := tab x i t
        let line := f.row i
        let z := line.step i y e
        if lo * line.num < z * f.det then
          walk f g r q lo fixed fuel (i+1) (busy || exceptional t) y z
        else []
      else []

def zero : Vec := fun _ => 0

def scan (g : Block) (r : Nat) (q : Gate) (fixed : Vec) (busy : Bool) :=
  let f := setup g r
  walk f g r q (q.floor f.det) fixed r 0 busy zero 27

def close (g : Block) (_r : Nat) (i j : Nat) :=
  if i=j then 3 else cell g i j

def colour (g : Block) (r : Nat) (i : Nat) : Nat :=
  (List.range r).foldl (fun b j => b +
    (if close g r i j = 3 ∨ close g r i j = 7 then 97 else 0) +
    (if exceptional (close g r i j) then 307 else 0) +
    (if all r (fun k => close g r i k == close g r j k) then 1 else 0)) 0

def two64 : Nat := 18446744073709551616

def nextColour (g : Block) (r : Nat) (c : Array Nat) (i : Nat) : Nat :=
  let v := ((List.range r).foldl (fun b j => b +
    ((if close g r i j = 3 ∨ close g r i j = 7 then 1 else 0) +
    (if exceptional (close g r i j) then 15397 else 0)) * c[j]?.getD 0)
    (c[i]?.getD 0 * 11400714819323198485)) % two64
  ((v ^^^ (v >>> 29)) * 5871781006564002453) % two64

def colours (g : Block) (r : Nat) : Nat → Array Nat
  | 0 => ((List.range r).map (colour g r)).toArray
  | n+1 =>
    let c := colours g r n
    ((List.range r).map (nextColour g r c)).toArray

def rowKey (g : Block) (r : Nat) (i : Nat) :=
  let l := List.range r
  let mass := (l.filter fun j => all r (fun k => close g r i k == close g r j k)).length
  let first := l.foldr (fun j t => 2*t +
    (if close g r i j = 3 ∨ close g r i j = 7 then 1 else 0)) 0
  let second := l.foldr (fun j t => 2*t + if exceptional (close g r i j) then 1 else 0) 0
  (r-mass,first,second)

def keyLe (a b : Nat × Nat × Nat × Nat) :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧
    (a.2.2.1 < b.2.2.1 ∨ (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 ≤ b.2.2.2))))))


def placeBy {α : Type} (cmp : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if cmp x y then x :: y :: ys else y :: placeBy cmp x ys

def ordered {α : Type} (xs : List α) (cmp : α → α → Bool) : List α :=
  xs.foldr (placeBy cmp) []

def order (g : Block) (r : Nat) : List Nat :=
  let c := colours g r 4
  let pairs := (List.range r).map (fun i =>
    let k := rowKey g r i
    ((k.1,c[i]?.getD 0,k.2),i))
  (ordered pairs (fun a b => (keyLe a.1 b.1))).map Prod.snd

def permute (g : Block) (r : Nat) (o : List Nat) :=
  block r (fun i j => cell g (o[i]?.getD 0) (o[j]?.getD 0))

def tidy (g : Block) (r : Nat) := permute g r (order g r)

def first (g : Block) (r : Nat) :=
  scan g r (primary r (setup g r).det) zero (used g r)

def children (g : Block) (r : Nat) :=
  (first g r).map (fun a => tidy (new g r a.x) (r+1))

def distinct (xs : List Block) := (Std.TreeSet.ofList xs).toList

def layer : Nat → List Block
  | 0 => [[]]
  | r+1 => distinct ((layer r).flatMap (fun g => children g r))

def finish (g : Block) (r : Nat) (a b : Choice) (t : Int) : Block :=
  new (new g r a.x) (r+1) (tab b.x r t)

def result (g : Block) (r : Nat) (a b : Choice) (t : Int) :=
  let f := setup g r
  let z := f.det * t - total (fun i => f.image r a.x i * b.x i) r
  (a.val*b.val - z^2) / f.det

def possible (D : Int) : Bool :=
  let n := D.natAbs
  decide (cut < D ∧ n.sqrt^2 = n)

def second (g : Block) (r : Nat) (a : Choice) :=
  scan g r (secondary (setup g r).det a.val) a.x a.busy

def ends (g : Block) (r : Nat) :=
  (first g r).flatMap fun a =>
    (second g r a).flatMap fun b =>
      (digits b.busy).filterMap fun t =>
        if possible (result g r a b t) then some (tidy (finish g r a b t) (r+2)) else none

def leaves := distinct ((layer 25).flatMap (fun g => ends g 25))

end Global27
