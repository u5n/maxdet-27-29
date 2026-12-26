import Cover.FinishKernel
import Cover.Odd.Bundle
import Global29.RankCheck

/-!
# Terminal answers

At an odd-vector leaf, reuse the kernel proof already attached to
the bundle. The other leaves are either a rank obstruction on the
restored matrix or a permutation into a separate unlabelled table.
All relabellings check a full 29 by 29 signed-digit code.
-/
namespace Upper29.Cover.Ends
open OddLift

def thin (seen : Nat) : Sparse → Bool
  | [] => true
  | (j,t)::v => !seen.testBit j && decide (t.natAbs ≤ 7) &&
      thin (seen ||| (1 <<< j)) v

def identify (g h : Raw) (p : Nat) : Bool :=
  let π := perm 28 p
  permutes π 29 && every 29 (fun j => thin 0 (h.col j)) &&
    (drawing 29 g (fun i j => weight 29 (π i) (π j)) == key 29 h)

inductive Answer
  | rank (m : Global29.Mark)
  | trial (b : Bundle) (i p : Nat)
  | free (i p : Nat)

def Answer.valid (pool : List Raw) (g : Raw) (N : Nat) : Answer → Bool
  | .rank m => m.check g 29
  | .trial b i p =>
    match b.rows[i]? with
    | none => false
    | some t => (N == (2^28*t.k.toNat)^2) && identify g t.raw p
  | .free i p =>
    match pool[i]? with
    | none => false
    | some h => identify g h p

structure Ticket where
  y : Nat
  t : Int
  answer : Answer

def tickets (pool : List Raw) (list : List Ticket) : Callback :=
  fun y t g N => list.any fun a =>
    (a.y == y) && (a.t == t) && a.answer.valid pool g N

end Upper29.Cover.Ends
