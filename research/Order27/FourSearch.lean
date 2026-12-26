import Order27.ExtensionData
import Mathlib.Data.Nat.Sqrt

/-! # Four-letter extension search

Each block records its numbers of 3, −5 and 7. The fourth count,
for −1, is recovered by subtraction. We keep every feasible triple,
including ones with more exceptional entries than a candidate can have.
The order key is used only to sort equal-sized blocks.
-/
namespace Order27.Four
open Extensions

structure Box where
  three : ℕ
  minus : ℕ
  seven : ℕ
  deriving DecidableEq, Repr

def Box.ok (d : Box) (r : ℕ) := d.three + d.minus + d.seven ≤ r

def Box.rank (d : Box) := d.three + 32*d.minus + 1024*d.seven

def Box.shift (d : Box) (r : ℕ) := r + d.three + 2*d.seven - d.minus

def Box.weight (d : Box) (r : ℕ) :=
  let u := d.three + 2*d.seven
  let m := d.minus
  16 * (d.three*(r+3) + m*(r+9) + 2*d.seven*(2*r+9) - (u-m+(m-u))^2)

def cost (p r : ℕ) (d : Box) := p / (6+r) * d.weight r
def load (p r : ℕ) (d : Box) := p / (6+r) * d.shift r

def energy (p : ℕ) : List ℕ → List Box → ℕ
  | r::L, d::D => cost p r d + energy p L D
  | _, _ => 0

def occupancy (p : ℕ) : List ℕ → List Box → ℕ
  | r::L, d::D => load p r d + occupancy p L D
  | _, _ => 0

def net (p w a b : ℕ) := gross p w a - penalty (5*w) b

def floorSquare : ℕ := 198087192576^2

inductive Valid : List ℕ → List Box → Prop
  | nil : Valid [] []
  | cons {r : ℕ} {d : Box} {L : List ℕ} {D : List Box}
      (ok : d.ok r) (rest : Valid L D) : Valid (r::L) (d::D)

def Sorted (r₀ k₀ : ℕ) : List ℕ → List Box → Prop
  | r::L, d::D => (r₀ = r → k₀ ≤ d.rank) ∧ Sorted r d.rank L D
  | _, _ => True

def raw (r : ℕ) : List Box :=
  (List.range (r+1)).flatMap fun s =>
  (List.range (r-s+1)).flatMap fun m =>
  (List.range (r-s-m+1)).map fun t => ⟨t,m,s⟩

def leWeight (r : ℕ) (d e : Box) := decide (d.weight r ≤ e.weight r)
def addBox (r : ℕ) (d : Box) : List Box → List Box
  | [] => [d]
  | e::ds => if leWeight r d e then d::e::ds else e :: addBox r d ds

def sortBoxes (r : ℕ) : List Box → List Box
  | [] => []
  | d::ds => addBox r d (sortBoxes r ds)

def options (r : ℕ) := sortBoxes r (raw r)

def rows (r p w a limit : ℕ) (test : Box → ℕ → Bool) : List Box → Bool
  | [] => true
  | d::ds =>
    let aa := a + cost p r d
    if gross p w aa < limit then true
    else test d aa && rows r p w a limit test ds

abbrev Record := List ℕ × List Box

def visit (p w limit : ℕ) (test : List Box → Bool) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → List Box → Bool
  | [], _, _, a, b, rev =>
    let v := net p w a b
    if v < limit then true
    else
      let q := v/(96*p)
      if q.sqrt^2 = q then test rev.reverse else true
  | r::L, r₀, k₀, a, b, rev =>
    rows r p w a limit (fun d aa =>
      if r₀ = r ∧ d.rank < k₀ then true
      else visit p w limit test L r d.rank aa (b + load p r d) (d::rev)) (options r)

def scan (L : List ℕ) (test : List Box → Bool) :=
  let p := prodPart 6 L
  visit p (partSum 6 L) (target floorSquare p) test L 0 0 0 0 []

end Order27.Four
