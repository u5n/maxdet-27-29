import Cover.CoarseKernel
import Cover.FilterKernel
import Cover.Odds
import Cover.Pool

/-!
# Lossless hints for a registered terminal task

Only parsed values enter the checker. All cutoffs, indices, ranks,
permutations and signed integer vectors in the hints are untrusted.
The odd-record branches carry a checked bundle by construction.
-/
namespace Upper29.Cover.Ends.Fast

noncomputable def decodeTicket (code : Nat) : Ticket :=
  let y := code &&& 324518553658426726783156020576255
  let t := (((code >>> 108) &&& 15 : Nat) : Int)-7
  let z := code >>> 112
  let m := z >>> 1
  let i := m &&& 65535
  let p := (m >>> 16) <<< 20
  let ans := if z%2 = 1 then Answer.rank (Filter.mark 29 m)
    else if i < 21730 then Answer.trial (odds.get (i/32)) (i%32) p
    else Answer.free (i-21730) p
  ⟨y,t,ans⟩

abbrev Block := Nat × List (Nat × List Nat)

noncomputable def decodeBand (z : Block) : Band :=
  let x := z.1
  let q := x &&& ((1 <<< 80)-1)
  let bits := (x >>> 80) &&& ((1 <<< 1728)-1)
  let sum := (((x >>> 1808) &&& ((1 <<< 72)-1) : Nat) : Int) - 2361183241434822606848
  let start := (x >>> 1880) &&& 65535
  let count := (x >>> 1896) &&& 65535
  let slots := z.2.map fun t => (t.1,t.2.map decodeTicket)
  ⟨⟨q,bits,sum,start,count,flags slots⟩,slots⟩

structure Packet where
  trim : Trim
  blocks : List Block

namespace Packet

noncomputable def rows (p : Packet) := p.blocks.map decodeBand

def head (p : Packet) (s : Sheet) : Bool :=
  p.trim.ok s && bounds (p.trim.next s) p.blocks.length

noncomputable def tail (p : Packet) (s : Sheet) : Bool :=
  bands pool (p.trim.next s) 0 p.rows

noncomputable def valid (p : Packet) (s : Sheet) : Bool := p.head s && p.tail s

end Packet
end Upper29.Cover.Ends.Fast
