import Cover.Kernel

/-! A table of sorted border profiles, packed in 104 bits per word.
The auxiliary displacement vector only guesses the address of the word. -/
namespace Upper29.Cover

structure Book where
  size : Nat
  groups : Nat
  base : Nat
  offset : Nat
  words : Nat

def Book.get (a : Book) (i : Nat) : Nat :=
  (a.words >>> (104*i)) &&& 20282409603651670423947251286015

def Book.slot (a : Book) (z : Nat) : Nat :=
  let jump := (a.offset >>> (16 * (z % a.groups))) &&& 65535
  ((z % a.base) + jump) % a.size

def Book.hit (a : Book) (z : Nat) : Bool :=
  decide (a.size > 0) && (a.get (a.slot z) == z)

end Upper29.Cover
