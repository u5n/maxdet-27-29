import Cover.Census
import Global29.ShortKernel

/-!
# Additional pruning before the final two-ray tests

A hint addresses one registered 28-point determinant, independently
of the other address. Its rejection can be reused for both positions.
The hints are linear lists, so the kernel need not index a large table
once per address. Only their checked bit masks enter the pair scans.
-/
namespace Upper29.Cover.Ends.Fast

abbrev Hint := Nat

def addr (t : Hint) := t &&& 65535

def shadow : List Hint → Nat
  | [] => 0
  | t::ts => (1 <<< addr t) ||| shadow ts

def fits (s : Sheet) (t : Hint) : Bool :=
  let k := addr t
  Global29.Short.drop s.g s.page.D.toNat (s.reg.val k) (s.reg.word k) (t >>> 16)

def inspectHints (s : Sheet) (bits : Nat) (ts : List Hint) : Bool :=
  (shadow ts == bits) && ts.all (fits s)

def mark (z : Band) (bits : Nat) : Bar := {z.bar with keep := flags z.slots ||| bits}

def tick (bits : Nat) (pool : List Raw) (s : Sheet) (k : Nat) (z : Band) : Bool :=
  evenFlag bits k ||
    (inspect s.g s.reg (mark z bits) s.page.D.toNat k &&
      z.slots.all fun t => evenFlag bits t.1 || pair s (mark z bits) k t.1 (tickets pool t.2))

def ticks (bits : Nat) (pool : List Raw) (s : Sheet) (k : Nat) : List Band → Bool
  | [] => true
  | z::zs => tick bits pool s k z && ticks bits pool s (k+1) zs

noncomputable def Packet.checkHints (p : Packet) (s : Sheet) (bits : Nat) (ts : List Hint) :=
  inspectHints (p.trim.next s) bits ts

noncomputable def Packet.ticks (p : Packet) (s : Sheet) (bits : Nat) :=
  Fast.ticks bits pool (p.trim.next s) 0 p.rows

end Upper29.Cover.Ends.Fast
