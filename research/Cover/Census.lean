import Cover.Packet

/-!
# A bound on the number of remaining ordered address pairs

The first half of the check needs no square tests or terminal lookups.
It certifies a list of intervals covering the required ordered pairs.
-/
namespace Upper29.Cover.Ends.Fast

def lower (z : Block) := (z.1 >>> 1880) &&& 65535
def width (z : Block) := (z.1 >>> 1896) &&& 65535

def bounded (r : Register) (D k : Nat) (z : Block) : Bool :=
  let e := r.val k
  let stop := lower z+width z
  decide (lower z ≤ k) &&
    ((lower z == 0) || decide (e < r.val (lower z-1))) &&
    (decide (r.size ≤ stop) || decide (e*r.val stop ≤ goal.toNat*D))

def prepared (r : Register) (D k : Nat) : List Block → Bool
  | [] => true
  | z :: xs => bounded r D k z && prepared r D (k+1) xs

def area : List Block → Nat
  | [] => 0
  | z :: xs => width z + area xs

def Packet.census (p : Packet) (s : Sheet) (n h m : Nat) : Bool :=
  p.head s && prepared p.trim.reg s.page.D.toNat 0 p.blocks &&
    (p.trim.size == n) && (p.blocks.length == h) && (area p.blocks == m)

end Upper29.Cover.Ends.Fast
