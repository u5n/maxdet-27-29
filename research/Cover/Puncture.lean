import Global29.RankCheck

/-!
# Two families of short records for the last cases

The three compact models repeat at most six shifted rows. The eleven
punctured models expose 28 vertices first and move the recorded omitted
coordinate to the last position. The omission field documents this
reordering and is not used to claim completeness.
-/
namespace Upper29.Cover.OddLift

structure Compact where
  number : Nat
  labels : Nat
  blocks : Nat

structure Puncture where
  number : Nat
  omitted : Nat
  raw : Raw
  boundary : Nat
  mark : Global29.Mark

def Puncture.test (a : Puncture) := a.mark.check a.raw 28

def edge (x i : Nat) : Int :=
  let t := (x >>> (4*i)) &&& 15
  1+4*((t:Int)-8)

end Upper29.Cover.OddLift
