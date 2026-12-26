import Cover.Sieve

/-!
# Restore relative order after sorting the two columns independently

Tokens consist of the complete old column and one digit. At each place
choose a digit with the same token column, and remove only the first
copy. If two consecutive positions have both equal old columns and
equal first digits, keep the second digits weakly decreasing.
-/
namespace Upper29.Cover.Ends

def atDigit (word i : Nat) := nibble word (26-i)
def dev (word i : Nat) : Int := (atDigit word i : Int)-7

abbrev Tile := Sparse × Nat

def tile (g : Raw) (word i : Nat) : Tile := (g.col i,atDigit word i)

def options (pool : List Tile) (c : Sparse) :=
  ((pool.filter fun p => p.1 == c).map Prod.snd).eraseDups

def violation (g : Raw) (x i z d : Nat) : Bool :=
  decide (0 < i) && (g.col (i-1) == g.col i) &&
  (atDigit x (i-1) == atDigit x i) && decide (nibble z 0 < d)

def restore (g : Raw) (x : Nat) (halt : Nat → Bool)
    (pool : List Tile) (i z : Nat) : Nat → Bool
  | 0 => halt z
  | n+1 =>
    (options pool (g.col i)).all fun d =>
      violation g x i z d ||
      restore g x halt (pool.erase (g.col i,d)) (i+1) ((z <<< 4)+d) n

def placeBoth (g : Raw) (x y : Nat) (halt : Nat → Bool) :=
  restore g x halt ((List.range 27).map (tile g y)) 0 0 27

def joinEnd (v : Sparse) (r : Nat) (t : Int) : Sparse :=
  if t == 0 then v else v ++ [(r,t)]

def vector (b : Nat → Int) : Nat → Sparse
  | 0 => []
  | k+1 => joinEnd (vector b k) k (b k)

def addPoint (g : Raw) (b : Nat → Int) (r : Nat) : Raw :=
  ⟨(List.range r).map (fun i => joinEnd ((g.col i).filter (fun p => decide (p.1 < r))) r (b i))
    ++ [vector b r]⟩

def secondRow (y : Nat) (t : Int) (i : Nat) :=
  if i=27 then t else dev y i

def joined (g : Raw) (x y : Nat) (t : Int) : Raw :=
  addPoint (addPoint g (dev x) 27) (secondRow y t) 28

end Upper29.Cover.Ends

