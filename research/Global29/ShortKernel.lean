import Cover.Sieve
import Global29.ShortTables

/-!
# Packed certificates for a codimension-one odd-vector obstruction

All computations use nonnegative integers, with signed coefficient offsets.
The first three primes have 32-bit headers. An absent second or third prime
is represented by 1. Each leaf stores 27 coefficients, 27 quotients, the
last coefficient q and the signed even multiplier c.
-/
namespace Global29.Short
open Upper29 Upper29.Cover Upper29.Cover.Ends Upper29.Cover.Sprint

def smallPrime (p : Nat) : Bool :=
  if p≤2 then p==2 else if p≤3 then true else if p≤5 then p==5
  else if p≤7 then p==7 else if p≤11 then p==11 else if p≤16 then p==13
  else if p≤256 then Nat.gcd p Table.m16 == 1
  else if p≤65536 then Nat.gcd p Table.m256 == 1
  else if p≤1048576 then Nat.gcd p Table.m1024 == 1
  else if p≤16777216 then Nat.gcd p Table.m4096 == 1
  else if p≤268435456 then Nat.gcd p Table.m16384 == 1
  else decide (p≤4294967296) && (Nat.gcd p Table.m65536 == 1)

def head (hint i : Nat) := (hint >>> (32*i)) &&& 4294967295

def layer (hint i : Nat) := hint >>> (192+1360*i)

def coef (t i : Nat) := (t >>> (40*i)) &&& 1099511627775

def quot (t i : Nat) := (t >>> (1080+8*i)) &&& 255

def last (t : Nat) := (t >>> 1296) &&& 1099511627775

def offset (t : Nat) := (t >>> 1336) &&& 16777215

def units (g : Raw) : List Sparse := ((List.range 27).map g.col).eraseDups

def scale (g : Raw) := 134217728 * 7^((26-(units g).length)/2)

def small (v : Sparse) : Bool := every 27 fun i => decide (-31 ≤ value v i ∧ value v i ≤ 31)

def low (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => low f n + (f n <<< (256*n))

def high (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (high f n <<< 256) + f n

def modBase := (1 <<< 256 : Nat)-1

def tap (x y : Nat) := ((x*y) >>> 6656) &&& modBase

def total (x : Nat) := x % modBase

def mask (g : Raw) (v : Sparse) := low (fun i => if g.col i==v then 1 else 0) 27

def coeff (v : Sparse) (i : Nat) := (32+value v i).toNat

def weights (v : Sparse) := high (coeff v) 27

def combine (g : Raw) (f : Sparse → Nat) :=
  ((units g).map (fun v => mask g v * f v)).sum

def ones := low (fun _ => 1) 27

def M : Nat := 549755813888

def cross (g : Raw) (u : Nat) := combine g (fun v => tap u (weights v))

def bias (g : Raw) := combine g (fun v => total (weights v))

def digit (word i : Nat) := nibble word (26-i)

def Fan.read (a : Fan) (t : Nat) :=
  ((((t &&& a.cut) * a.copies) >>> a.offset) &&& a.mask)

def spread (t : Nat) :=
  fan40_5.read t + (fan40_5.read (t >>> 200) <<< 1280) +
    (fan40_5.read (t >>> 400) <<< 2560) + (fan40_5.read (t >>> 600) <<< 3840) +
    (fan40_5.read (t >>> 800) <<< 5120) + (fan40_2.read (t >>> 1000) <<< 6400)

def checkRows (g : Raw) (word m E t : Nat) : Bool :=
  let u := spread t
  let v := fan8_27.read (t >>> 1080)
  let y := fan4_27R.read word
  let a := total u
  let q := last t
  let c := offset t
  let j := c-8388608+(8388608-c)
  let b := total v
  let l := tap u (fan8_27R.read (t >>> 1080))
  let h := tap u (fan4_27.read word)
  let z := total y
  ((a+q)%2 == 1) && (c%2==0) &&
    (28*u + 4*cross g u + 4*q*y + (3401*M+128*m)*ones ==
      m*v + (127*a+27*q)*ones + 4*M*bias g) &&
    decide (m*(l+3456*M) + q*(4*h+729*M+29*q) + j*j*E <
      m*(128*a+M*b) + q*(4*M*z+27*a) + 29*m*m)

def right (D p r t : Nat) : Bool :=
  (last t*r + D*8388608)%p == D*offset t%p

def left (D p r t : Nat) : Bool :=
  (last t*r + D*offset t)%p == D*8388608%p

def witness (p r D N : Nat) : Bool :=
  ((p==1) || smallPrime p) && ((r*r + D*N*N)%p == 0)

def drop (g : Raw) (D e word hint : Nat) : Bool :=
  let p := head hint 0
  let a := head hint 1
  let q := head hint 2
  let b := head hint 3
  let r := head hint 4
  let c := head hint 5
  let N := scale g
  let E := e/(N*N)
  let m := p*q*r
  let test := fun t => right D p a t && checkRows g word m E t
  let u := layer hint 0
  let v := layer hint 1
  let w := layer hint 2
  let z := layer hint 3
  (hint != 0) && (units g).all small &&
    decide (1 < p ∧ m < 274877906944) &&
    (Nat.gcd p q == 1) && (Nat.gcd (p*q) r == 1) &&
    (Nat.gcd m (D*N) == 1) && (E%m==0) && (Nat.gcd m (E/m) == 1) &&
    witness p a D N && witness q b D N && witness r c D N &&
    (test u && right D q b u && right D r c u) &&
    ((q==1) || (test v && left D q b v && right D r c v)) &&
    ((r==1) || ((test w && right D q b w && left D r c w) &&
      (test z && left D q b z && left D r c z)))

end Global29.Short
