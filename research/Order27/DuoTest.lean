import Order27.FourProof
import Order27.Threshold

/-! # Two ordinary columns encoded by one four-letter column

The code 2y−x takes −1, −5, 7, 3 on the four patterns of the two
columns. Counts of the last three letters suffice for the two
diagonal inverse forms and their mixed product. We discard prefixes
whose combined diagonal energy is already too high.
-/
namespace Order27.Duo
open Four (Box)
open Extensions (energy occupancy load simple)
open Forced (z d diff)

def second : ℕ := 41498502183737125502976

def fst (b : Box) := b.three + b.minus
def snd (b : Box) := b.three + b.seven

def spill (p r t : ℕ) := 16 * (p/(6+r)) * t * (r-t)

def extra (p : ℕ) : List ℕ → List ℕ → ℕ
  | r::L, t::ts => spill p r t + extra p L ts
  | _, _ => 0

def diag (p w : ℕ) (L ts : List ℕ) :=
  d p w * (6*w + energy p L ts) + 6*(diff (4*occupancy p L ts) w)^2

def encoded (p w : ℕ) (L : List ℕ) (D : List Box) :=
  d p w * (6*w + Four.energy p L D) + 6*(diff (4*Four.occupancy p L D) (5*w))^2

def left (o : Bool) (v : ℕ) := if o then 12*v else 0
def right (o : Bool) (v : ℕ) := if o then 0 else 4*v

def square (p w l r c : ℕ) (o : Bool) :=
  (diff (c + left o (z p w)) (l+4*r+right o (z p w)))^2

def sizeAt (p w l r c : ℕ) (o : Bool) :=
  d p w * (16*(27*z p w-l)*(27*z p w-r) - square p w l r c o)

def meets (s p w l r c : ℕ) (o : Bool) : Bool :=
  decide (256*s*(z p w)^2 ≤ sizeAt p w l r c o)

def tip (s p w : ℕ) (L : List ℕ) (test : List Box → Bool → Bool) (D : List Box) :=
  let xs := D.map fst
  let ys := D.map snd
  if simple L xs || simple L ys then true
  else
    let l := diag p w L xs
    let r := diag p w L ys
    let c := encoded p w L D
    (!meets s p w l r c false || test D false) &&
      (!meets s p w l r c true || test D true)

def gate (p w a b f : ℕ) :=
  d p w * (d p w * (1344*p-48*w-a) -
    6*((4*b+4*p-2*w)^2 + (4*f+4*p-2*w)^2))^2

def visit (p w limit : ℕ) (test : List Box → Bool) :
    List ℕ → ℕ → ℕ → ℕ → List Box → Bool
  | [], _, _, _, rev => test rev.reverse
  | r::L, a, b, f, rev =>
    (Four.raw r).all fun t =>
      let aa := a + spill p r (fst t) + spill p r (snd t)
      let bb := b + load p r (fst t)
      let ff := f + load p r (snd t)
      if gate p w aa bb ff < limit then true
      else visit p w limit test L aa bb ff (t::rev)

def check (s : ℕ) (L : List ℕ) (test : List Box → Bool → Bool) :=
  let p := prodPart 6 L
  let w := partSum 6 L
  let limit := 64 * s * (z p w)^2
  if gate p w 0 0 0 < limit then true
  else visit p w limit (tip s p w L test) L 0 0 0 []

end Order27.Duo
