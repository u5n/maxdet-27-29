import Global29.Kernel

/-!
# Compressed exact certificates

Every matrix is recovered from its whole key. A diagonal multiplier
and a lower triangular integer matrix certify its determinant.
An additional dual vector checks the bound on one deletion.
The first f columns are empty in the sparse deviation encoding.
They agree against every later elimination row, so only a single
anchor needs to be evaluated.
-/
namespace Global29
open Upper29 Upper29.Cover

/-- Decode an unsigned data word as one vector of signed coefficients. -/
def unpacked (data j : Nat) : Int :=
  let w := (data &&& 127) + 1
  let h := 1 <<< w
  (((data >>> (7+w*j)) &&& (h-1) : Nat) : Int) - ((h >>> 1 : Nat) : Int)

def coeff (f i data k : Nat) : Int :=
  if i < k then 0 else if k < f then unpacked data 0 else unpacked data (k-f+1)

def checkSum (f i data : Nat) : Bool :=
  ((f:Int)*unpacked data 0 + total (fun k => unpacked data (k+1)) (i+1-f) ==
    -28 * unpacked data 0)

def dot (g : Raw) (f i data j : Nat) : Int :=
  g.cross (coeff f i data) (-28 * unpacked data 0) j

def checkRow (g : Raw) (f i data : Nat) : Bool :=
  checkSum f i data &&
  every (i-f) (fun j => dot g f i data (f+j) == 0)

/-- A 5-bit index and a 3-bit nonzero digit form one byte. -/
def sparseCol (data : Nat) : Nat → Sparse
  | 0 => []
  | k+1 =>
    let t := data &&& 255
    if t=0 then [] else (t &&& 31, (t >>> 5 : Nat) - (4:Int)) :: sparseCol (data >>> 8) k

def sparseRaw (f n data : Nat) : Raw :=
  ⟨List.replicate f [] ++ (List.range n).map fun j => sparseCol (data >>> (40*j)) 5⟩

def blank (g : Raw) (f : Nat) := every f (fun j => g.col j == [])

def mass (g : Raw) (f n : Nat) : Int :=
  28*(n:Int)*(28+f) + 28*(n:Int)^2 +
  4*(28+(f:Int))*total (fun k => width (g.col (f+k))) n

def rowData (rows : List Nat) (f i : Nat) := (rows[i-f]?).getD 0

def main (rows : List Nat) (f i : Nat) : Int :=
  if i < f then 28+(i:Int) else unpacked (rowData rows f i) (i-f+1)

def leading (g : Raw) (rows : List Nat) (f i : Nat) : Int :=
  if i < f then 28*(29+(i:Int)) else dot g f i (rowData rows f i) i

def triangle (g : Raw) (rows : List Nat) (f n : Nat) (D : Int) : Bool :=
  let diag := product (main rows f) (f+n)
  decide (diag ≠ 0) &&
  (D*diag == product (leading g rows f) (f+n)) &&
  every n (fun j => checkRow g f (f+j) (rowData rows f (f+j)))

def dual (g : Raw) (f n i data : Nat) (cap : Int) : Bool :=
  let j := f+n-1
  let u := coeff f j data i
  let v := dot g f j data i
  decide (f ≤ i ∧ i < f+n ∧ 0 < u ∧ 0 < v ∧ scale*v ≤ cap*u) &&
  checkSum f j data &&
  every n (fun k => decide (i=f+k) || (dot g f j data (f+k) == 0))

def patch (bits n i : Nat) : Nat :=
  (bits >>> (8*n*i)) &&& ((1 <<< (8*n))-1)

def pinch (f n line k : Nat) : Int :=
  if f ≤ k ∧ k < f+n then (((line >>> (8*(k-f))) &&& 255 : Nat) : Int)-128 else 0

def pinned (g : Raw) (f n bits : Nat) (i : Nat) : Bool :=
  let u := pinch f n (patch bits n i)
  every n fun j =>
    let v := applySparse u (g.col (f+j))
    if i=j then decide (v ≠ 0) else v == 0

def active (n bits : Nat) := (List.range n).filter fun j => !(patch bits n j == 0)

def supports (g : Raw) (f n bits : Nat) := (active n bits).all (pinned g f n bits)

structure Cert where
  f : Nat
  n : Nat
  cols : Nat
  D : Int
  rows : List Nat
  probe : Nat
  index : Nat
  pins : Nat
  rates : Rates

namespace Cert

def raw (v : Cert) := sparseRaw v.f v.n v.cols

def check (v : Cert) (src : Layer) (r i : Nat) : Bool :=
  let g := v.raw
  let f := v.f
  let n := v.n
  decide (0 < f ∧ f+n=r) && blank g f &&
  suitable g r && (key r g == src.get i) &&
  triangle g v.rows f n v.D && dual g f n v.index v.probe v.rates.hi &&
  supports g f n v.pins &&
  v.rates.sound (29-r) f n (active n v.pins).length (mass g f n) v.D goal

end Cert
end Global29
