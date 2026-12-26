import Panel26.Counts.Grid
import Panel26.Hull.Profiles

/-!
# Checking the list of projected multiplicities

The checker knows only local keys, three costs, and seven moments.
No sign matrix or equivalence search is used by the finite calculation.
-/

namespace Panel26.Counts
open Hull

abbrev Bag := List (Key × Int)

def score (f : Key → Int) : Bag → Int
  | [] => 0
  | (x,d)::t => d*f x + score f t

def Key.pp (x : Key) := x.p*x.p
def Key.qq (x : Key) := x.q*x.q
def Key.pq (x : Key) := x.p*x.q
def Key.ph (x : Key) := x.p*x.h
def Key.qh (x : Key) := x.q*x.h
def Key.pk (x : Key) := x.p*x.k
def Key.qk (x : Key) := x.q*x.k

def P (M : Param) (x : Key) := M.r*x.p + M.a*x.k
def Q (M : Param) (x : Key) := M.r*x.q + M.c*x.k
def R (M : Param) (x : Key) :=
  2*M.r*(M.a*x.p+M.c*x.q+2*M.r*x.h+2*M.s*x.k) - 54*x.k

def orient (a b c n : Int) : Cell :=
  if a < 0 ∨ a = 0 ∧ (b < 0 ∨ b=0 ∧ c < 0) then ⟨-a,-b,-c,n⟩ else ⟨a,b,c,n⟩

def put (d : Cell) : List Cell → List Cell
  | [] => [d]
  | e::t =>
    if d.a=e.a ∧ d.b=e.b ∧ d.c=e.c then ⟨d.a,d.b,d.c,d.count+e.count⟩::t
    else if d.a < e.a ∨ d.a=e.a ∧ (d.b < e.b ∨ d.b=e.b ∧ d.c<e.c) then d::e::t
    else e::put d t

def pack (M : Param) : Bag → List Cell
  | [] => []
  | (x,n)::t => if n=0 then pack M t
    else put (orient (P M x) (Q M x) (R M x) n) (pack M t)

def tailBag (A B C D E F : Int) : Bag :=
  [(⟨1,0,0,0⟩,A),(⟨0,1,0,0⟩,B),(⟨1,0,-1,0⟩,C),
   (⟨0,1,-1,0⟩,D),(⟨1,0,0,-1⟩,E),(⟨0,1,0,-1⟩,F)]

def remaining (M : Param) (L : Bag) : Bag :=
  let C := M.s*M.a+score Key.ph L
  let D := M.s*M.c+score Key.qh L
  let E := M.r*M.a+score Key.pk L
  let F := M.r*M.c+score Key.qk L
  let A := 14 + M.a*M.a-score Key.pp L-C-E
  let B := 14 + M.c*M.c-score Key.qq L-D-F
  tailBag A B C D E F

def valid : Bag → Bool
  | (_,A)::(_,B)::L => decide (0 < A ∧ 0 < B) && L.all (fun x => decide (0 ≤ x.2))
  | _ => false

def check (M : Param) (L : Bag) : Bool :=
  if score Key.pq L = M.a*M.c ∧ valid (remaining M L) = true then
    decide (pack M (L ++ remaining M L) ∈ family M.r)
  else true

def add (x : Key) (n : Int) (L : Bag) := if n=0 then L else (x,n)::L

def choices : List Int := [0,1,2,3]

def walk (M : Param) : List Key → Int → Int → Int → Bag → Bool
  | [], w,u,v,L => if w=0 ∧ u=0 ∧ v=0 then check M L else true
  | d::t,w,u,v,L => choices.all fun n =>
    if n*d.w≤w ∧ n*d.u≤u ∧ n*d.v≤v then
      walk M t (w-n*d.w) (u-n*d.u) (v-n*d.v) (add d n L)
    else true

def proved (M : Param) := walk M M.extra M.w M.u M.v []

end Panel26.Counts
