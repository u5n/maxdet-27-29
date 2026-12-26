import Init

/-!
# Signed column types for three-dimensional projections

One cell represents `count` occurrences of either orientation of a
column. Even functions can be summed without recording the orientation.
-/
namespace Panel26.Hull

structure Cell where
  a : Int
  b : Int
  c : Int
  count : Int
  deriving DecidableEq, Repr

def total (f : Int → Int → Int → Int) : List Cell → Int
  | [] => 0
  | d :: t => d.count * f d.a d.b d.c + total f t

end Panel26.Hull
