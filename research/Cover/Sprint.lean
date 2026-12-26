import Cover.Book

/-!
# Natural arithmetic for the three-row tail

An input digit d is the signed deviation plus seven. Pack these digits
from high to low into 80-bit limbs, and the elimination coefficients in
the opposite direction. Their dot product is then one limb of an ordinary
natural-number product. A separate short code stores the same digits
in 4-bit limbs for the exact output table.
-/
namespace Upper29.Cover.Sprint

def input (x i : Nat) : Nat := (x >>> (64*i)) &&& 18446744073709551615

def expand (x : Nat) : Nat → Nat
| 0 => 0
| i+1 => expand x i + (input x i <<< (80*i))

def tap (x y i : Nat) := ((x*y) >>> (80*i)) &&& 1208925819614629174706175

def left (u i d : Nat) (s : Int) : Nat :=
  4*tap u d i + (-27*s).toNat

def right (q : Nat) (s : Int) : Nat :=
  36893488147419103232*q+(27*s).toNat

def diff (v w : Nat) : Nat := (v-w)+(w-v)

def check (p : Probe) (W E d q : Nat) : Bool :=
  let h := p.scale * p.coeff 26 p.index
  decide (h < 0) ||
    let z := diff (left (expand p.bits 26) 25 d p.sum) (right q p.sum)
    decide (h.toNat*E+W*(z*z) ≤ W*(p.scale^2).toNat)

def finish (a : Book) (p : Page) (d q tag R : Nat) : Bool :=
  !(p.probes.all (fun z => check z p.W.toNat (R+p.floor.toNat) d q)) ||
    a.hit tag

def ray (f : Nat → Nat → Bool) (up : Bool) (cost R m : Nat)
    (d y : Nat) : Nat → Bool
| 0 => true
| n+1 =>
  let rem := R-cost*(y*y)
  (rem == 0) || (f d rem && ray f up cost R m (if up then d+1 else d-1) (y+m) n)

def choose (f : Nat → Nat → Bool) (c R m hi L H : Nat) : Bool :=
  let k := min hi ((H-L)/m)
  ray f false c R m k (diff (L+k*m) H) (k+1) &&
  ray f true c R m (k+1) (L+(k+1)*m-H) (hi-k)

def walk (halt : Nat → Nat → Nat → Nat → Bool)
    (i d q tag R prev : Nat) : List Line → Bool
| [] => halt d q tag R
| a :: rest =>
  let x := d <<< 80
  let l := left (expand a.bits i) i x a.sum
  let h := right q a.sum
  let hi := if a.twin then prev else 13
  choose (fun t rem => walk halt (i+1) (x+t) (q+t) ((tag <<< 4)+t) rem t rest)
    a.cost.toNat R (4*(unpack a.bits i).toNat) hi l h

def span (a : Book) (p : Page) : Bool :=
  decide (0 ≤ p.floor) &&
  walk (finish a p) 0 0 0 0 (29*p.W-p.floor).toNat 13 p.lines

def valid (a : Book) (src : Layer) (i : Nat) (g : Raw) (p : Page) : Bool :=
  suitable g 26 && (key 26 g == src.get i) &&
    p.algebra g 26 goal && span a p

end Upper29.Cover.Sprint
