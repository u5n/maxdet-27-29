import Global29.Check
import Global29.RankCheck

/-!
# Simultaneous selection and rank rejection for whole tables

An even tag is twice an address into the retained table. An odd tag
contains a sparse principal matrix and a projection-rank witness.
The two equalities of complete keys are checked in the respective branches.
-/
namespace Upper29.Cover.Filter
open Global29

def decode (r data : Nat) : Raw :=
  ⟨(List.range r).map fun j => sparseCol (data >>> (56*j)) 7⟩

def mark (r data : Nat) : Mark :=
  ⟨data &&& 31, (data >>> 5) &&& ((1 <<< r)-1),
    (data >>> (5+r)) &&& 31, data >>> (10+r)⟩

def entry (src dst : Layer) (r i code : Nat) : Bool :=
  if code%2 = 0 then
    decide (code/2 < dst.size) && (src.get i == dst.get (code/2))
  else
    let g := decode r (code >>> 1)
    let m := mark r (code >>> (1+56*r))
    suitable g r && (key r g == src.get i) && m.check g r

def check (src dst : Layer) (r i : Nat) : List Nat → Bool
  | [] => true
  | h::t => entry src dst r i h && check src dst r (i+1) t

end Upper29.Cover.Filter
