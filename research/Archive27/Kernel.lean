/-!
# Executable checks for the order-27 archive

Only Lean's prelude is needed to check the numerical data.  Integer signs,
divisibility and large packed arrays are reduced by the kernel.  Theorems
linking these definitions to sign Gram matrices are imported separately.
-/

namespace Archive27

abbrev Shape := List Nat
def count : Shape → Nat
  | [] => 1
  | a::s => (a+1)*count s

def spread (step : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => spread step g i + (g i <<< (step*i))

def ones (w n : Nat) := ((1 <<< (w*n)) - 1) / ((1 <<< w) - 1)

def nonzero (w n r q : Nat) : Nat :=
  let mask := ones w n * ((1 <<< r)-1)
  (((q &&& mask) + mask) >>> r) &&& ones w n

def keep (w n r q p : Nat) : Nat :=
  let full := (1 <<< w)-1
  p &&& ((nonzero w n r q * full) ^^^ (ones w n * full))

def multiple31 (w n a : Nat) : Bool :=
  let c := a / 31
  decide (c * 31 = a) &&
    decide (c &&& (ones w n * ((1 <<< (w-5))-1)) = c)

def below (w n a t : Nat) : Bool :=
  decide (a &&& (ones w n * (1 <<< t)) = 0)

abbrev V := Nat → Nat
abbrev M := Nat → Nat → Nat
def sh (v : V) : V := fun i => v (i+1)
def tail (a : M) : M := fun i j => a (i+1) (j+1)
def packL (w : Nat) : Shape → V → Nat
| [], _ => 0
| a::s, b =>
  let x := packL w s (sh b)
  if a = 0 then x else
  let p := (ones w (count s)) * b 0
  spread (w*count s) (fun i => x + p*i) (a+1)
def packQ (w : Nat) : Shape → M → V → Nat → Nat
| [], _, _, z => z
| a::s, A, b, z =>
  let x := packQ w s (tail A) (sh b) z
  if a = 0 then x else
  let u := packL w s (fun i => A 0 (i+1)+A (i+1) 0)
  let p := ones w (count s)
  spread (w*count s) (fun i => x + (u + p * (b 0+A 0 0*i))*i) (a+1)

abbrev ZM := Nat → Nat → Int
abbrev ZV := Nat → Int

def total (f : ZV) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

def each (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => each f n && f n

def residue (m : Nat) (z : Int) : Nat := (z % (m : Int)).toNat

/-- Packs the values of (2x-ℓ)ᵀA(2x-ℓ)-z with coefficients reduced mod m. -/
def polynomial (w : Nat) (s : Shape) (ℓ : ZV) (m : Nat) (A : ZM) (z : Int) : Nat :=
  let b := fun i => -2 * total (fun j => (A i j + A j i) * ℓ j) s.length
  let c := total (fun i => total (fun j => A i j * ℓ i * ℓ j) s.length) s.length - z
  packQ w s (fun i j => residue m (4 * A i j))
    (fun i => residue m (b i)) (residue m c)

def digit (w x i : Nat) := (x >>> (w*i)) % (1 <<< w)

def signed (w x i : Nat) := (digit w x i : Int) - (1 <<< (w-1) : Nat)

/-- The first class is a singleton.  The other class sizes follow in order.
`index` is zero-based.  `root` is a label from the archive, unused in the
proof of exclusion.  Packed matrices are row-major, low bits first. -/
structure Row where
  index : Nat
  root : Nat
  rest : Shape
  labels : Nat
  blocks : Nat
  t : Nat
  cw : Nat
  inverse : Nat
  kind : Nat
  dual : Nat
  r : Nat
  w : Nat

namespace Row

def shape (a : Row) : Shape := 0 :: a.rest

def m (a : Row) := a.shape.length

def size (a : Row) (i : Nat) : Int := (1 :: a.rest).getD i 0

def group (a : Row) (i : Nat) := digit 5 a.labels i % a.m

def B (a : Row) : ZM := fun i j => signed 4 a.blocks (a.m*i+j)

def C (a : Row) : ZM := fun i j => signed a.cw a.inverse (a.m*i+j)

def D (a : Row) : ZM := fun i j => signed 6 a.dual (a.m*i+j)

def groupsOK (a : Row) : Bool :=
  each (fun i => decide (total (fun u => if a.group u = i then 1 else 0) 27 = a.size i)) a.m

def inverseOK (a : Row) : Bool :=
  each (fun i => each (fun j =>
    decide (24*a.C i j + total (fun h => a.B i h * a.size h * a.C h j) a.m =
       (a.t : Int) * a.B i j)) a.m) a.m

def moment (a : Row) (i j : Nat) : Int :=
  (if i = j then 24 * a.size i else 0) + a.size i * a.size j * a.B i j

def target (a : Row) : Int :=
  total (fun i => total (fun j => a.D i j * a.moment i j) a.m) a.m

def magnitude (a : Row) : Int :=
  total (fun i => total (fun j => (a.D i j).natAbs * a.size i * a.size j) a.m) a.m

def Q (a : Row) :=
  polynomial a.w a.shape a.size (1 <<< a.r) a.C (3*(a.t:Int))

def keepP (a : Row) (p : Nat) :=
  keep a.w (count a.shape) a.r a.Q (polynomial a.w a.shape a.size p a.D 0)

def dualOK (a : Row) : Bool :=
  if a.kind = 0 then
    decide (nonzero a.w (count a.shape) a.r a.Q = ones a.w (count a.shape))
  else if a.kind = 1 then
    decide (a.target % 31 ≠ 0) && multiple31 a.w (count a.shape) (a.keepP 31)
  else
    decide (25 ≤ a.w) && decide (a.target < 0) && decide (a.magnitude ≤ 16384) &&
      below a.w (count a.shape) (a.keepP 32768) 14

def ok (a : Row) : Bool :=
  decide (0 < a.t) && decide (15 ≤ a.w) && decide (a.r + 10 ≤ a.w) &&
  decide (a.shape.sum ≤ 27) && a.groupsOK && a.inverseOK && a.dualOK

end Row

abbrev Checked := { a : Row // a.ok = true }

end Archive27
