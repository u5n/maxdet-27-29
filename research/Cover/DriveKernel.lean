import Cover.Book

/-!
# Checked relabeling of 27-point borders in address order

A route is a 20-bit child index and 27 five-bit coordinates. The
remaining five bits of the enclosing 160-bit field are ignored.
-/
namespace Upper29.Cover.Sprint

def route (z h : Nat) : Nat := (z >>> (160*h)) &&& 1461501637330902918203684832716283019655932542975

def readSparse (word : Nat) : Nat → Sparse
  | 0 => []
  | i+1 => update i (((word / 16^(25-i)%16:Nat) : Int)-7) (readSparse word i)

def drive (dst : Layer) (g : Raw) (a : Book) (i z k : Nat) : Bool :=
  validate dst 26 g (readSparse (a.get k) 26) (route z (k-i))

def batch (dst : Layer) (g : Raw) (a : Book) (i n z : Nat) : Bool :=
  every n fun t => drive dst g a i z (i+t)

end Upper29.Cover.Sprint
