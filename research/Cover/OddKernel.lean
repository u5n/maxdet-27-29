import Global29.Check

/-!
# Integer witnesses used at the leaves of the two-point search

The lower-bound test is independent of the choice of elimination order
and of the orientation of the sign matrix. The multiplier vector is
compressed by an arbitrary common integer factor. Each proposed edge
is unpacked as a sparse term. All equations use unbounded integers.
-/
namespace Upper29.Cover.OddLift
open Global29

structure Trial where
  number : Nat
  k : Int
  blanks : Nat
  offsets : Nat
  edges : Nat
  scale : Int
  width : Nat
  vector : Nat
  corrections : Nat

namespace Trial

def col (t : Trial) (i : Nat) : Sparse :=
  let offset := (t.offsets >>> (12*i)) &&& 4095
  sparseCol (t.edges >>> (8*(offset >>> 5))) (offset &&& 31)

def raw (t : Trial) : Raw :=
  ⟨List.replicate t.blanks [] ++ (List.range (29-t.blanks)).map t.col⟩

def a (t : Trial) (i : Nat) : Int :=
  if i < 29 then
    let v := (t.vector >>> (i*t.width)) &&& ((1 <<< t.width)-1)
    t.scale * ((v:Int) - ((1 <<< (t.width-1) : Nat) : Int))
  else 0

def b (t : Trial) (i : Nat) : Int :=
  let d := (t.corrections >>> (2*i)) &&& 3
  if i < 29 then (d:Int)-1 - (t.a i+t.k/2)/t.k else 0

def v (t : Trial) (i : Nat) : Int := t.a i+t.k*t.b i

def test (t : Trial) : Bool :=
  let g := t.raw
  let z := total t.a 29
  let u := total t.v 29
  decide (0 < t.k) && (total t.b 29 % 2 == 1) &&
  every 29 (fun j => g.cross t.a z j % (4*t.k^2) == 0) &&
  decide (total (fun j => g.cross t.v u j*t.v j) 29 < 29*t.k^2)

end Trial
end Upper29.Cover.OddLift
