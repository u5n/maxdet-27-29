import Cover.Restore

/-!
# Exact terminal verification once an ordered pair passes the mask

The callback only runs at possible squares above the original threshold.
It receives the restored second word, the last digit, the full sparse
matrix and its exact unscaled determinant.
-/
namespace Upper29.Cover.Ends
open Sprint

abbrev Callback := Nat → Int → Raw → Nat → Bool

def Bar.product (a : Bar) (D y : Nat) : Int :=
  let w := spreadWord y
  let u := Sprint.left (expand a.bits 27) 26 w a.sum
  let v := Sprint.right (w%1208925819614629174706175) a.sum
  ((D/a.q:Nat):Int)*((u:Int)-v)

def atEnd (D e f : Nat) (c t : Int) : Nat :=
  let z := (D:Int)*(1+4*t)-c
  (e*f-z.natAbs*z.natAbs)/D

def finish (g : Raw) (a : Bar) (D e f x : Nat) (visit : Callback) (y : Nat) : Bool :=
  let c := a.product D y
  every 14 fun i =>
    let t := (i:Int)-7
    let N := atEnd D e f c t
    decide (N ≤ goal.toNat) || skip ((49*N) >>> 56) || visit y t (joined g x y t) N

def pair (s : Sheet) (a : Bar) (k l : Nat) (visit : Callback) :=
  placeBoth s.g (s.reg.word k) (s.reg.word l)
    (finish s.g a s.page.D.toNat (s.reg.val k) (s.reg.val l) (s.reg.word k) visit)

end Upper29.Cover.Ends
